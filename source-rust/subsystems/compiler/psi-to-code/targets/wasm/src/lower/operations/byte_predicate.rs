// Byte predicates observe the selected window only. The checked Psi operand
// supplies its current length even when the backing storage is larger.
use crate::wasm::codec::{BlockType, Instruction, MemArg};
use crate::wasm::lower::function::FnLowerCtx;
use crate::wasm::lower::storage::{
    emit_addr_add, emit_addr_const, emit_addr_load, resolve_field_in_layout,
};
use diagnostics::Diagnostic;
use terminal_psi::ByteSequencePredicate;
use terminal_psi::control_flow::ByteSequenceOperand;

pub(super) fn emit(
    context: &mut FnLowerCtx<'_>,
    operand: &ByteSequenceOperand,
    predicate: ByteSequencePredicate,
    destination: u32,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    use Instruction::*;

    if predicate == ByteSequencePredicate::NonEmpty {
        context.push_value_as_i64(operand.length(), out);
        out.extend([I64Eqz, I32Eqz, LocalSet(destination)]);
        return Ok(());
    }
    emit_data_pointer(context, operand, out)?;
    out.push(LocalSet(context.tmp_addr_a));
    context.push_value_as_i64(operand.length(), out);

    // Only reaching the end between complete characters succeeds. Any
    // rejection within the loop branches out with the result still false.
    out.extend([
        LocalSet(context.tmp_i64_a),
        Block(BlockType::Empty),
        Loop(BlockType::Empty),
        LocalGet(context.tmp_i64_a),
        I64Eqz,
        LocalTee(destination),
        BrIf(1),
    ]);
    read_byte(context, out);
    match predicate {
        ByteSequencePredicate::NoNul => out.extend([I32Eqz, BrIf(1)]),
        ByteSequencePredicate::AsciiOnly => out.extend([I32Const(128), I32GeU, BrIf(1)]),
        ByteSequencePredicate::ValidUtf8 => utf8_tail(context, out),
        ByteSequencePredicate::NonEmpty => unreachable!("length-only predicate"),
    }
    out.extend([Br(0), End, End]);
    Ok(())
}

fn emit_data_pointer(
    context: &mut FnLowerCtx<'_>,
    operand: &ByteSequenceOperand,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let projection = operand.storage_projection();
    let (offset, selected, _) =
        context.resolve_projection_addr(projection.root, projection.path, out);
    let invalid = || {
        vec![Diagnostic::error(
            "Wasm byte predicate requires a byte storage layout",
        )]
    };
    let (indirect, data_offset) = if let Some(field) = projection.field {
        let (field_offset, _, field_type) =
            resolve_field_in_layout(context.layouts, selected.ok_or_else(invalid)?, None, field)
                .ok_or_else(invalid)?;
        let carrier = field_type.byte_sequence_carrier().ok_or_else(invalid)?;
        if carrier.is_borrowed() {
            (true, field_offset)
        } else {
            (false, field_offset + context.layouts.pointer_size)
        }
    } else {
        let (1, _, _, indirect, data_offset) = context
            .resolve_element_indexing(selected)
            .ok_or_else(invalid)?
        else {
            return Err(invalid());
        };
        (indirect, data_offset)
    };
    if indirect {
        emit_addr_load(offset + data_offset, context.is_memory64, out);
    } else if offset + data_offset != 0 {
        emit_addr_const(offset + data_offset, context.is_memory64, out);
        emit_addr_add(context.is_memory64, out);
    }
    Ok(())
}

// Leave the unsigned byte on the stack and advance the address-width cursor.
// The caller checks the remaining u64 count before each read.
fn read_byte(context: &FnLowerCtx<'_>, out: &mut Vec<Instruction>) {
    use Instruction::*;
    let cursor = context.tmp_addr_a;
    let remaining = context.tmp_i64_a;
    out.extend([
        LocalGet(cursor),
        I32Load8U(MemArg {
            align: 0,
            offset: 0,
        }),
        LocalGet(cursor),
    ]);
    emit_addr_const(1, context.is_memory64, out);
    emit_addr_add(context.is_memory64, out);
    out.extend([
        LocalSet(cursor),
        LocalGet(remaining),
        I64Const(1),
        I64Sub,
        LocalSet(remaining),
    ]);
}

fn utf8_tail(context: &FnLowerCtx<'_>, out: &mut Vec<Instruction>) {
    use Instruction::*;
    let lead = context.tmp_i32_a;
    let second = context.tmp_i32_b;
    // ASCII completes the scalar. Only C2..F4 can start a multibyte scalar.
    out.extend([
        LocalTee(lead),
        I32Const(0x80),
        I32LtU,
        BrIf(0),
        LocalGet(lead),
        I32Const(0xc2),
        I32Sub,
        I32Const(0xf4 - 0xc2),
        I32GtU,
        BrIf(1),
    ]);
    for threshold in [0xc2, 0xe0, 0xf0] {
        if threshold != 0xc2 {
            out.extend([LocalGet(lead), I32Const(threshold), I32LtU, BrIf(0)]);
        }
        out.extend([LocalGet(context.tmp_i64_a), I64Eqz, BrIf(1)]);
        read_byte(context, out);
        if threshold == 0xc2 {
            out.push(LocalTee(second));
        }
        out.extend([I32Const(0x80), I32Sub, I32Const(0x3f), I32GtU, BrIf(1)]);
        if threshold == 0xc2 {
            // Reject overlong forms, surrogates, and values above U+10FFFF.
            for (prefix, boundary, invalid) in [
                (0xe0, 0xa0, I32LtU),
                (0xed, 0x9f, I32GtU),
                (0xf0, 0x90, I32LtU),
                (0xf4, 0x8f, I32GtU),
            ] {
                out.extend([
                    LocalGet(lead),
                    I32Const(prefix),
                    I32Eq,
                    LocalGet(second),
                    I32Const(boundary),
                    invalid,
                    I32And,
                    BrIf(1),
                ]);
            }
        }
    }
}
