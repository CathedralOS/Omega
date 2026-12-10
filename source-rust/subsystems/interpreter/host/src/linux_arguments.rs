//! Checked Linux x86-64 static ELF initial-stack argument view for embedded and
//! hosted Psi execution.
//!
//! Per the System V AMD64 ABI, the Linux kernel enters a static ELF executable
//! with `rsp` pointing at `[argc][argv[0]]...[argv[argc - 1]][NULL][envp...]`.
//! This adapter validates that stack image, retains `argc` and the `argv` table
//! privately, and serves `ProcessArguments::count` and
//! `ProcessArguments::argument` only for the exact admitted `Arguments` view.
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, IntegerValue};
use terminal_interpreter::{
    TerminalByteSequenceValue, TerminalEffect, TerminalEffectHandler, TerminalEffectRejection,
    TerminalEffectResult, TerminalImportAdapter, TerminalImportSignature, TerminalInstance,
    TerminalScalarValue, TerminalStructuralValue,
};

use std::sync::Arc;

/// Validated Linux x86-64 static ELF argument view retaining the initial stack
/// image privately.
#[derive(Debug, Clone)]
pub struct LinuxStaticElfArguments {
    inner: Arc<LinuxStaticElfArgumentsInner>,
}

#[derive(Debug)]
struct LinuxStaticElfArgumentsInner {
    argc: u64,
    stack_bytes: Box<[u8]>,
    arg_ranges: Box<[(usize, usize)]>,
}

impl LinuxStaticElfArguments {
    /// Construct a valid System V AMD64 static ELF initial stack image for
    /// `args` at 16-byte aligned `initial_rsp`.
    pub fn build_initial_stack(initial_rsp: u64, args: &[&[u8]]) -> Result<Vec<u8>, String> {
        if !initial_rsp.is_multiple_of(16) {
            return Err("Linux static ELF initial_rsp must be 16-byte aligned".into());
        }
        for (index, arg) in args.iter().enumerate() {
            if arg.contains(&0) {
                return Err(format!(
                    "Linux static ELF argument {index} contains an embedded NUL byte"
                ));
            }
        }
        // Layout: [argc: u64][argv[0..argc]: u64][NULL: u64][NUL-terminated strings...]
        let header_slots = args
            .len()
            .checked_add(2)
            .ok_or_else(|| "Linux static ELF argument count overflow".to_string())?;
        let header_bytes = header_slots
            .checked_mul(8)
            .ok_or_else(|| "Linux static ELF header size overflow".to_string())?;
        let strings_bytes: usize = args.iter().try_fold(0usize, |acc, arg| {
            acc.checked_add(arg.len())
                .and_then(|n| n.checked_add(1))
                .ok_or_else(|| "Linux static ELF string table size overflow".to_string())
        })?;
        let total_bytes = header_bytes
            .checked_add(strings_bytes)
            .ok_or_else(|| "Linux static ELF stack image size overflow".to_string())?;
        let mut stack = vec![0u8; total_bytes];
        stack[0..8].copy_from_slice(&(args.len() as u64).to_le_bytes());

        let mut string_offset = header_bytes;
        for (index, arg) in args.iter().enumerate() {
            let ptr = initial_rsp
                .checked_add(string_offset as u64)
                .ok_or_else(|| "Linux static ELF argument pointer overflow".to_string())?;
            let slot_offset = 8 + index * 8;
            stack[slot_offset..slot_offset + 8].copy_from_slice(&ptr.to_le_bytes());
            stack[string_offset..string_offset + arg.len()].copy_from_slice(arg);
            stack[string_offset + arg.len()] = 0;
            string_offset += arg.len() + 1;
        }
        // Trailing NULL slot at 8 + args.len() * 8 is already zeroed.
        Ok(stack)
    }

    /// Parse and validate a System V AMD64 static ELF initial stack image.
    ///
    /// Rejects unaligned `initial_rsp`, truncated headers, missing trailing
    /// `NULL`, out-of-range `argv` pointers, and unterminated argument strings.
    pub fn from_initial_stack(initial_rsp: u64, stack_bytes: &[u8]) -> Result<Self, String> {
        if !initial_rsp.is_multiple_of(16) {
            return Err("Linux static ELF initial_rsp must be 16-byte aligned".into());
        }
        if stack_bytes.len() < 8 {
            return Err("Linux static ELF initial stack is too short for argc".into());
        }
        let argc = u64::from_le_bytes(stack_bytes[0..8].try_into().expect("8 bytes for argc"));
        let argv_slots = argc
            .checked_add(1)
            .ok_or_else(|| "Linux static ELF argc overflow".to_string())?;
        let header_bytes = argv_slots
            .checked_add(1)
            .and_then(|slots| slots.checked_mul(8))
            .ok_or_else(|| "Linux static ELF header size overflow".to_string())?;
        let header_bytes = usize::try_from(header_bytes)
            .map_err(|_| "Linux static ELF header exceeds host address space".to_string())?;
        if stack_bytes.len() < header_bytes {
            return Err("Linux static ELF initial stack is truncated before argv NULL".into());
        }
        let null_offset = header_bytes - 8;
        let null_slot = u64::from_le_bytes(
            stack_bytes[null_offset..null_offset + 8]
                .try_into()
                .expect("8 bytes for argv NULL"),
        );
        if null_slot != 0 {
            return Err("Linux static ELF argv table is missing its trailing NULL pointer".into());
        }
        let argc_usize = usize::try_from(argc)
            .map_err(|_| "Linux static ELF argc exceeds host address space".to_string())?;
        let mut arg_ranges = Vec::with_capacity(argc_usize);
        for index in 0..argc {
            arg_ranges.push(Self::scan_argument_range(initial_rsp, stack_bytes, index)?);
        }
        Ok(Self {
            inner: Arc::new(LinuxStaticElfArgumentsInner {
                argc,
                stack_bytes: stack_bytes.into(),
                arg_ranges: arg_ranges.into_boxed_slice(),
            }),
        })
    }

    /// Number of arguments (`argc`) at `[initial_rsp]`.
    pub fn count(&self) -> u64 {
        self.inner.argc
    }

    /// Return the pre-validated byte slice for `argv[index]`. An empty argument
    /// yields a zero-length slice.
    pub fn argument(&self, index: u64) -> Result<&[u8], String> {
        let Some(&(start, end)) = usize::try_from(index)
            .ok()
            .and_then(|idx| self.inner.arg_ranges.get(idx))
        else {
            return Err(format!(
                "Linux static ELF argument index {index} is out of range for argc {}",
                self.inner.argc
            ));
        };
        Ok(&self.inner.stack_bytes[start..end])
    }

    fn scan_argument_range(
        initial_rsp: u64,
        stack_bytes: &[u8],
        index: u64,
    ) -> Result<(usize, usize), String> {
        let slot_offset = 8usize
            .checked_add(
                usize::try_from(index)
                    .ok()
                    .and_then(|i| i.checked_mul(8))
                    .ok_or_else(|| "Linux static ELF argv index overflow".to_string())?,
            )
            .ok_or_else(|| "Linux static ELF argv slot overflow".to_string())?;
        let ptr_bytes = stack_bytes
            .get(slot_offset..slot_offset + 8)
            .ok_or_else(|| format!("Linux static ELF argv slot {index} is out of bounds"))?;
        let ptr = u64::from_le_bytes(ptr_bytes.try_into().expect("8 bytes for argv pointer"));
        let rel = ptr.checked_sub(initial_rsp).ok_or_else(|| {
            format!("Linux static ELF argv[{index}] pointer precedes initial_rsp")
        })?;
        let start = usize::try_from(rel)
            .map_err(|_| format!("Linux static ELF argv[{index}] pointer out of range"))?;
        let tail = stack_bytes
            .get(start..)
            .ok_or_else(|| format!("Linux static ELF argv[{index}] pointer exceeds stack image"))?;
        let nul = tail
            .iter()
            .position(|&byte| byte == 0)
            .ok_or_else(|| format!("Linux static ELF argv[{index}] is missing a NUL terminator"))?;
        Ok((start, start + nul))
    }

    /// Service a `ProcessArguments::count` or `ProcessArguments::argument`
    /// boundary call from the Psi interpreter, verifying that the borrowed
    /// `Arguments` value matches `expected_root` and that `index < argc`.
    pub fn handle_boundary_call(
        &self,
        expected_root: &TerminalStructuralValue,
        count_boundary: BoundaryMachineId,
        argument_boundary: BoundaryMachineId,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let TerminalEffect::BoundaryCall {
            site,
            arguments,
            structural_arguments,
            ..
        } = effect
        else {
            return Err(TerminalEffectRejection::new(
                "ProcessArguments expects a boundary call effect",
            ));
        };
        let [actual_args] = structural_arguments.as_slice() else {
            return Err(TerminalEffectRejection::new(
                "ProcessArguments requires the exact admitted Arguments view",
            ));
        };
        if actual_args != expected_root {
            return Err(TerminalEffectRejection::new(
                "ProcessArguments rejected a fabricated or mismatched Arguments view",
            ));
        }
        if site.boundary == count_boundary {
            if !arguments.is_empty() {
                return Err(TerminalEffectRejection::new(
                    "ProcessArguments::count accepts no scalar arguments",
                ));
            }
            return Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                value: IntegerValue::Unsigned(u128::from(self.inner.argc)),
            }));
        }
        if site.boundary == argument_boundary {
            let [
                TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(raw_index),
                    ..
                },
            ] = arguments.as_slice()
            else {
                return Err(TerminalEffectRejection::new(
                    "ProcessArguments::argument requires a single u64 index",
                ));
            };
            let index = u64::try_from(*raw_index).map_err(|_| {
                TerminalEffectRejection::new("ProcessArguments::argument index exceeds u64")
            })?;
            let bytes = self.argument(index).map_err(|_| {
                TerminalEffectRejection::new(
                    "ProcessArguments::argument index is out of range for argc",
                )
            })?;
            let sequence = TerminalByteSequenceValue::copy(bytes, None).map_err(|_| {
                TerminalEffectRejection::new("ProcessArguments::argument failed to copy byte view")
            })?;
            return Ok(TerminalEffectResult::ByteSequence(sequence));
        }
        Err(TerminalEffectRejection::new(
            "unexpected boundary call for ProcessArguments",
        ))
    }

    /// Bind both `ProcessArguments::count` and `ProcessArguments::argument` on
    /// `instance`, validating every call against `expected_root`.
    pub fn bind_instance<'host>(
        &self,
        instance: &mut TerminalInstance<'host, '_>,
        expected_root: TerminalStructuralValue,
        count_boundary: BoundaryMachineId,
        argument_boundary: BoundaryMachineId,
    ) -> Result<(), String> {
        for slot in [count_boundary, argument_boundary] {
            let declaration = instance.import(slot).ok_or_else(|| {
                format!("ProcessArguments boundary slot {slot:?} is not declared")
            })?;
            let signature = TerminalImportSignature::from(declaration);
            let adapter = LinuxArgumentsImportAdapter {
                args: self.clone(),
                expected_root: expected_root.clone(),
                count_boundary,
                argument_boundary,
                signature,
            };
            instance
                .bind_import(slot, adapter)
                .map_err(|err| format!("failed to bind ProcessArguments slot {slot:?}: {err:?}"))?;
        }
        Ok(())
    }
}

struct LinuxArgumentsImportAdapter {
    args: LinuxStaticElfArguments,
    expected_root: TerminalStructuralValue,
    count_boundary: BoundaryMachineId,
    argument_boundary: BoundaryMachineId,
    signature: TerminalImportSignature,
}

impl TerminalEffectHandler for LinuxArgumentsImportAdapter {
    fn handle_effect(&mut self, _effect: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
        Err(TerminalEffectRejection::new(
            "ProcessArguments requires a value-returning effect",
        ))
    }

    fn handle_effect_result(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        self.args.handle_boundary_call(
            &self.expected_root,
            self.count_boundary,
            self.argument_boundary,
            effect,
        )
    }
}

impl TerminalImportAdapter for LinuxArgumentsImportAdapter {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn static_elf_arguments_roundtrip_and_refuse_malformed_images() {
        let rsp = 0x7fff_0000_0000u64;
        let stack =
            LinuxStaticElfArguments::build_initial_stack(rsp, &[b"omega", b"", b"--flag"]).unwrap();
        let view = LinuxStaticElfArguments::from_initial_stack(rsp, &stack).unwrap();
        assert_eq!(view.count(), 3);
        assert_eq!(view.argument(0).unwrap(), b"omega");
        assert_eq!(view.argument(1).unwrap(), b"");
        assert_eq!(view.argument(2).unwrap(), b"--flag");
        assert!(view.argument(3).is_err());

        // Cloning shares backing via Arc.
        let cloned = view.clone();
        assert!(Arc::ptr_eq(&view.inner, &cloned.inner));

        // Unaligned RSP, embedded NUL, missing NULL terminator, and unterminated string refused.
        assert!(LinuxStaticElfArguments::build_initial_stack(rsp + 8, &[b"a"]).is_err());
        assert!(LinuxStaticElfArguments::build_initial_stack(rsp, &[b"a\0b"]).is_err());
        assert!(LinuxStaticElfArguments::from_initial_stack(rsp + 8, &stack).is_err());
        let mut missing_null = stack.clone();
        missing_null[32] = 1;
        assert!(LinuxStaticElfArguments::from_initial_stack(rsp, &missing_null).is_err());
        let mut unterminated = stack.clone();
        *unterminated.last_mut().unwrap() = b'x';
        assert!(LinuxStaticElfArguments::from_initial_stack(rsp, &unterminated).is_err());
    }
}
