// Support module for `host::requests` that accumulates accounted diagnostic
// stream and log bytes across dependency waits until normal-return settlement.

use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};

#[derive(Default)]
pub(crate) struct BuildRequestOutput {
    pub(crate) log: BuildLog,
    stream_bytes: u64, // Cumulative bytes written through `SandboxWrite`, bounded by `diagnostic_output_bytes`.
}

impl BuildRequestOutput {
    pub(super) fn write_stream(
        &mut self,
        bytes: &[u8],
        limit: u64,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<(), String> {
        let consumed = self
            .stream_bytes
            .checked_add(u64::try_from(bytes.len()).map_err(|_| "Build stream size overflowed")?)
            .filter(|total| *total <= limit)
            .ok_or("Build diagnostic sink byte limit exceeded")?;
        self.log.append(bytes, false, account)?;
        self.stream_bytes = consumed;
        Ok(())
    }
}

#[derive(Default)]
pub(crate) struct BuildLog {
    bytes: Vec<u8>,
    storage: Vec<EvaluationStorageLease>, // One lease per non-empty append; held until `publish` transfers custody.
}

impl BuildLog {
    pub(crate) fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub(super) fn append(
        &mut self,
        bytes: &[u8],
        newline: bool,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<(), String> {
        let appended = bytes
            .len()
            .checked_add(usize::from(newline))
            .ok_or("Build log size overflowed")?;
        let count = u64::try_from(appended).map_err(|_| "Build log size overflowed")?;
        if appended == 0 {
            return Ok(());
        }
        // Reserve storage and charge log bytes before `try_reserve` so over-budget
        // writes fail closed without allocating memory.
        let storage = account
            .map(|account| {
                // Reserve storage and charge log bytes before `try_reserve` so over-budget
                // writes fail closed without allocating memory.
                let storage = account.reserve_site(0, 1, count)?;
                account.charge_build_log_bytes(count)?;
                Ok::<_, build_model::contracts::EvaluationAccountingError>(storage)
            })
            .transpose()
            .map_err(|error| format!("Build log accounting: {error}"))?;
        self.bytes
            .try_reserve(appended)
            .map_err(|_| "Build log allocation was refused")?;
        if let Some(storage) = storage {
            self.storage
                .try_reserve(1)
                .map_err(|_| "Build log reservation allocation was refused")?;
            self.storage.push(storage);
        }
        self.bytes.extend_from_slice(bytes);
        if newline {
            self.bytes.push(b'\n');
        }
        Ok(())
    }

    pub(crate) fn publish(self, account: &EvaluationInvocationAccount) -> Result<Vec<u8>, String> {
        let bytes = u64::try_from(self.bytes.len()).map_err(|_| "Build log size overflowed")?;
        account
            .charge_result_custody(u64::from(bytes != 0), bytes)
            .map_err(|error| error.to_string())?;
        Ok(self.bytes)
    }
}
