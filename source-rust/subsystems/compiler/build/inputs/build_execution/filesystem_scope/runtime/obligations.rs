// Required build output obligations, completion receipts, failure latching, and final custody charging for `filesystem_scope::runtime`.

use super::*;

impl BuildFilesystemRuntime {
    pub fn require(&mut self, path: &[u8]) -> Result<usize, String> {
        self.resolve(BUILD_OUTPUT_ROOT_IDENTITY, path)?;
        if self.effects.obligations.len()
            >= build_consent::filesystem_authority::MAX_BUILD_OUTPUT_OBLIGATIONS
        {
            return Err("Build required-output limit exhausted".into());
        }
        // Reject exact duplicates and ancestor/descendant overlaps so two
        // required outputs can never collide in the materialized output tree.
        if self.effects.obligations.iter().any(|obligation| {
            obligation.relative_path == path
                || is_descendant(&obligation.relative_path, path)
                || is_descendant(path, &obligation.relative_path)
        }) {
            return Err("Build required-output names collide".into());
        }
        let storage = message(self.account.reserve_site(0, 1, path.len() as u64))?;
        let identity = self.effects.obligations.len();
        self.effects
            .obligations
            .try_reserve(1)
            .map_err(|_| "cannot retain output obligation")?;
        self.effects
            .storage
            .try_reserve(1)
            .map_err(|_| "cannot retain output obligation reservation")?;
        self.effects.obligations.push(BuildOutputObligation {
            root: BUILD_OUTPUT_ROOT_IDENTITY,
            relative_path: copy_bytes(path)?,
            issued_at: self.effects.attempts.len(),
            state: BuildOutputObligationState::Pending,
            post_completion_mutations: Vec::new(),
        });
        self.effects.storage.push(storage);
        Ok(identity)
    }

    pub fn required_path(&self, obligation: usize) -> Result<&[u8], String> {
        let row = self
            .effects
            .obligations
            .get(obligation)
            .ok_or("unknown Build output requirement")?;
        if row.state != BuildOutputObligationState::Pending {
            return Err("Build output requirement was already consumed".into());
        }
        Ok(&row.relative_path)
    }

    pub fn can_complete(&self, obligation: usize, path: &[u8]) -> Result<bool, String> {
        let row = self
            .effects
            .obligations
            .get(obligation)
            .ok_or("unknown Build output requirement")?;
        if row.state != BuildOutputObligationState::Pending {
            return Err("Build output requirement was already consumed".into());
        }
        Ok(self.sealed.iter().any(|(sealed, _)| sealed == path))
    }

    pub fn complete_output(&mut self, obligation: usize, path: &[u8]) -> Result<usize, String> {
        let row = self
            .effects
            .obligations
            .get(obligation)
            .ok_or("unknown Build output requirement")?;
        if row.state != BuildOutputObligationState::Pending {
            return Err("Build output requirement was already consumed".into());
        }
        let sealed_at = self
            .sealed
            .iter()
            .find(|(sealed, _)| sealed == path)
            .map(|(_, ordinal)| *ordinal)
            .ok_or("Build output is not sealed")?;
        let receipt = self.effects.receipts.len();
        let completed_at = self.effects.attempts.len();
        let storage = message(self.account.reserve_site(0, 1, path.len() as u64))?;
        self.effects
            .receipts
            .try_reserve(1)
            .map_err(|_| "cannot retain output receipt")?;
        self.effects
            .storage
            .try_reserve(1)
            .map_err(|_| "cannot retain output receipt reservation")?;
        self.effects.receipts.push(BuildOutputReceipt {
            obligation,
            root: BUILD_OUTPUT_ROOT_IDENTITY,
            relative_path: copy_bytes(path)?,
            sealed_at,
            completed_at,
        });
        self.effects.storage.push(storage);
        self.effects.obligations[obligation].state = BuildOutputObligationState::Completed {
            completed_at,
            receipt,
        };
        Ok(receipt)
    }

    pub fn fail_output(
        &mut self,
        obligation: usize,
        diagnostic: &[u8],
        machine_name: &str,
    ) -> Result<(), String> {
        let storage = message(self.account.reserve_site(0, 1, diagnostic.len() as u64))?;
        self.effects
            .storage
            .try_reserve(1)
            .map_err(|_| "cannot retain output failure reservation")?;
        let row = self
            .effects
            .obligations
            .get_mut(obligation)
            .ok_or("unknown Build output requirement")?;
        if row.state != BuildOutputObligationState::Pending {
            return Err(
                "internal compiler error: Build output requirement was already fulfilled".into(),
            );
        }
        row.state = BuildOutputObligationState::Failed {
            failed_at: self.effects.attempts.len(),
            diagnostic: copy_bytes(diagnostic)?,
        };
        self.effects.storage.push(storage);
        let reason = format!(
            "required output `{}` of `{machine_name}` failed: {}",
            String::from_utf8_lossy(&row.relative_path),
            String::from_utf8_lossy(diagnostic)
        );
        self.refused = Some(Box::from(reason.as_str()));
        Err(reason)
    }

    pub fn finish(self) -> Result<BuildFilesystemEffects, String> {
        if let Some(reason) = self.refused {
            return Err(reason.into());
        }
        if self.incomplete_attempt.is_some() {
            return Err("Build filesystem operation did not complete".into());
        }
        let mut rows = 0u64;
        let mut bytes = 0u64;
        for attempt in &self.effects.attempts {
            rows = rows
                .checked_add(1)
                .ok_or("filesystem result row count overflowed")?;
            for path in &attempt.authorized_paths {
                bytes = bytes
                    .checked_add(path.relative_path.len() as u64)
                    .ok_or("filesystem result payload overflowed")?;
            }
        }
        for path in self
            .effects
            .obligations
            .iter()
            .map(|row| row.relative_path.as_slice())
            .chain(
                self.effects
                    .receipts
                    .iter()
                    .map(|row| row.relative_path.as_slice()),
            )
        {
            rows = rows
                .checked_add(1)
                .ok_or("filesystem result row count overflowed")?;
            bytes = bytes
                .checked_add(path.len() as u64)
                .ok_or("filesystem result payload overflowed")?;
        }
        message(self.account.charge_result_custody(rows, bytes))?;
        Ok(self.effects)
    }
}

fn is_descendant(path: &[u8], parent: &[u8]) -> bool {
    path.strip_prefix(parent)
        .is_some_and(|tail| tail.starts_with(b"/"))
}
