// Support pass in `wasm` that compacts redundant local/stack instruction pairs
// before serialization while keeping the codec literal for malformed-module tests.
use super::codec::Instruction;

pub(super) fn compact_body(body: &mut Vec<Instruction>, local_count: usize) {
    use Instruction::*;
    // The written prefix doubles as a stack. Removing one pair can expose another.
    let mut written = 0;
    for read in 0..body.len() {
        match (body[..written].last(), &body[read]) {
            (Some(LocalSet(destination)), LocalGet(source)) if destination == source => {
                body[written - 1] = LocalTee(*source);
            }
            (Some(LocalTee(local)), Drop) => body[written - 1] = LocalSet(*local),
            (Some(LocalTee(destination)), LocalSet(source)) if destination == source => {
                body[written - 1] = LocalSet(*source);
            }
            (Some(I32Const(_) | I64Const(_) | F32Const(_) | F64Const(_)), Drop) => written -= 1,
            // Never hide an invalid local index from binary validation.
            (Some(LocalGet(local)), Drop) if (*local as usize) < local_count => written -= 1,
            (Some(LocalGet(source)), LocalSet(destination))
                if source == destination && (*source as usize) < local_count =>
            {
                written -= 1;
            }
            (Some(LocalGet(source)), LocalTee(destination))
                if source == destination && (*source as usize) < local_count => {}
            _ => {
                if written != read {
                    body.swap(written, read);
                }
                written += 1;
            }
        }
    }
    body.truncate(written);
}
