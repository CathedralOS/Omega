// Compact binary IPC codec for the Linux confined Build program supervisor, compiled on every host so format tests run cross-platform.

use super::RunStatus;
use std::io;
use std::sync::Arc;
use wire::{codec_bytes, cursor::Cursor};

// @Volatile: wire framing shared between the host launcher and the Linux
// namespace supervisor in `linux.rs`.
const REQUEST_MAGIC: &[u8; 8] = b"OMGBREQ\0";
const STATUS_MAGIC: &[u8; 8] = b"OMGBSTS\0";
const IPC_VERSION: u32 = 1;

#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
#[derive(Debug, PartialEq, Eq)]
pub(super) struct SupervisorRequest {
    pub(super) arguments: Vec<Arc<str>>,
    pub(super) inputs: Vec<Vec<u8>>,
    pub(super) outputs: Vec<Vec<u8>>,
    pub(super) observation_socket: i32, // Inherited fd passed from the sponsor across `unshare`; must be >= 3 in the worker.
    pub(super) admission_probe: bool,
}

fn invalid_ipc(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

fn push_bytes(output_bytes: &mut Vec<u8>, bytes: &[u8]) {
    codec_bytes::push_count_u32(output_bytes, bytes.len());
    output_bytes.extend_from_slice(bytes);
}

fn read_slice<'a>(cursor: &mut Cursor<'a>) -> io::Result<&'a [u8]> {
    let len = cursor
        .counted(1)
        .map_err(|_| invalid_ipc("truncated IPC byte field length"))?;
    cursor
        .take(len)
        .map_err(|_| invalid_ipc("truncated IPC byte field payload"))
}

fn read_bytes(cursor: &mut Cursor<'_>) -> io::Result<Vec<u8>> {
    Ok(read_slice(cursor)?.to_vec())
}

#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(super) fn encode_request_parts<'a, A, I, O>(
    arguments: A,
    inputs: I,
    outputs: O,
    observation_socket: i32,
    admission_probe: bool,
) -> Vec<u8>
where
    A: ExactSizeIterator<Item = &'a [u8]> + Clone,
    I: ExactSizeIterator<Item = &'a [u8]> + Clone,
    O: ExactSizeIterator<Item = &'a [u8]> + Clone,
{
    let exact_len = REQUEST_MAGIC.len()
        + 4
        + 4
        + arguments.clone().map(|arg| 4 + arg.len()).sum::<usize>()
        + 4
        + inputs.clone().map(|input| 4 + input.len()).sum::<usize>()
        + 4
        + outputs
            .clone()
            .map(|output| 4 + output.len())
            .sum::<usize>()
        + 4
        + 1;
    let mut out = Vec::with_capacity(exact_len);
    codec_bytes::encode_header(&mut out, REQUEST_MAGIC, IPC_VERSION);
    codec_bytes::push_count_u32(&mut out, arguments.len());
    for arg in arguments {
        push_bytes(&mut out, arg);
    }
    codec_bytes::push_count_u32(&mut out, inputs.len());
    for input in inputs {
        push_bytes(&mut out, input);
    }
    codec_bytes::push_count_u32(&mut out, outputs.len());
    for output in outputs {
        push_bytes(&mut out, output);
    }
    codec_bytes::push_encoded(&mut out, observation_socket.to_le_bytes());
    out.push(u8::from(admission_probe));
    out
}

#[cfg(test)]
pub(super) fn encode_request(request: &SupervisorRequest) -> Vec<u8> {
    encode_request_parts(
        request.arguments.iter().map(|arg| arg.as_bytes()),
        request.inputs.iter().map(Vec::as_slice),
        request.outputs.iter().map(Vec::as_slice),
        request.observation_socket,
        request.admission_probe,
    )
}

#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(super) fn decode_request(bytes: &[u8]) -> io::Result<SupervisorRequest> {
    let mut cursor = Cursor::new(bytes);
    if cursor
        .take(REQUEST_MAGIC.len())
        .map_err(|_| invalid_ipc("truncated IPC request header"))?
        != REQUEST_MAGIC.as_slice()
    {
        return Err(invalid_ipc("invalid IPC request header"));
    }
    if cursor
        .u32()
        .map_err(|_| invalid_ipc("truncated IPC request version"))?
        != IPC_VERSION
    {
        return Err(invalid_ipc("unsupported IPC request version"));
    }
    let argument_count = cursor
        .counted(4)
        .map_err(|_| invalid_ipc("truncated IPC argument count"))?;
    let mut arguments = Vec::new();
    arguments
        .try_reserve_exact(argument_count)
        .map_err(|_| invalid_ipc("IPC argument count exceeds capacity"))?;
    for _ in 0..argument_count {
        let raw = read_slice(&mut cursor)?;
        let text =
            std::str::from_utf8(raw).map_err(|_| invalid_ipc("invalid UTF-8 in IPC argument"))?;
        arguments.push(Arc::from(text));
    }
    let input_count = cursor
        .counted(4)
        .map_err(|_| invalid_ipc("truncated IPC input count"))?;
    let mut inputs = Vec::new();
    inputs
        .try_reserve_exact(input_count)
        .map_err(|_| invalid_ipc("IPC input count exceeds capacity"))?;
    for _ in 0..input_count {
        inputs.push(read_bytes(&mut cursor)?);
    }
    let output_count = cursor
        .counted(4)
        .map_err(|_| invalid_ipc("truncated IPC output count"))?;
    let mut outputs = Vec::new();
    outputs
        .try_reserve_exact(output_count)
        .map_err(|_| invalid_ipc("IPC output count exceeds capacity"))?;
    for _ in 0..output_count {
        outputs.push(read_bytes(&mut cursor)?);
    }
    let observation_socket = i32::from_le_bytes(
        cursor
            .u32()
            .map_err(|_| invalid_ipc("truncated IPC socket fd"))?
            .to_le_bytes(),
    );
    let admission_probe = match cursor
        .byte()
        .map_err(|_| invalid_ipc("truncated IPC probe flag"))?
    {
        0 => false,
        1 => true,
        _ => return Err(invalid_ipc("invalid IPC probe flag")),
    };
    if cursor.remaining() != 0 {
        return Err(invalid_ipc("trailing bytes in IPC request"));
    }
    Ok(SupervisorRequest {
        arguments,
        inputs,
        outputs,
        observation_socket,
        admission_probe,
    })
}

#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(super) fn encode_status(status: &RunStatus) -> Vec<u8> {
    let capacity = if matches!(*status, RunStatus::Exited(_)) {
        17
    } else {
        13
    };
    let mut out = Vec::with_capacity(capacity);
    codec_bytes::encode_header(&mut out, STATUS_MAGIC, IPC_VERSION);
    match *status {
        RunStatus::Exited(code) => {
            out.push(0);
            codec_bytes::write_u32(&mut out, code);
        }
        RunStatus::StartFailed => out.push(1),
        RunStatus::AbnormalExit => out.push(2),
        RunStatus::TimedOut => out.push(3),
    }
    out
}

#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(super) fn decode_status(bytes: &[u8]) -> io::Result<RunStatus> {
    let mut cursor = Cursor::new(bytes);
    if cursor
        .take(STATUS_MAGIC.len())
        .map_err(|_| invalid_ipc("truncated IPC status header"))?
        != STATUS_MAGIC.as_slice()
    {
        return Err(invalid_ipc("invalid IPC status header"));
    }
    if cursor
        .u32()
        .map_err(|_| invalid_ipc("truncated IPC status version"))?
        != IPC_VERSION
    {
        return Err(invalid_ipc("unsupported IPC status version"));
    }
    let status = match cursor
        .byte()
        .map_err(|_| invalid_ipc("truncated IPC status tag"))?
    {
        0 => RunStatus::Exited(
            cursor
                .u32()
                .map_err(|_| invalid_ipc("truncated IPC exit code"))?,
        ),
        1 => RunStatus::StartFailed,
        2 => RunStatus::AbnormalExit,
        3 => RunStatus::TimedOut,
        _ => return Err(invalid_ipc("invalid IPC status tag")),
    };
    if cursor.remaining() != 0 {
        return Err(invalid_ipc("trailing bytes in IPC status"));
    }
    Ok(status)
}

#[cfg(test)]
mod tests {
    use super::{SupervisorRequest, decode_request, decode_status, encode_request, encode_status};
    use crate::RunStatus;

    #[test]
    fn request_and_status_round_trip_through_wire_codec() {
        let req = SupervisorRequest {
            arguments: vec!["--flag".into(), "value".into()],
            inputs: vec![b"in/a.txt".to_vec(), b"in/b.bin".to_vec()],
            outputs: vec![b"out/result".to_vec()],
            observation_socket: 7,
            admission_probe: true,
        };
        let encoded = encode_request(&req);
        assert_eq!(decode_request(&encoded).unwrap(), req);
        assert!(decode_request(&encoded[..encoded.len() - 1]).is_err());

        for status in [
            RunStatus::Exited(0),
            RunStatus::Exited(42),
            RunStatus::StartFailed,
            RunStatus::AbnormalExit,
            RunStatus::TimedOut,
        ] {
            let encoded = encode_status(&status);
            assert_eq!(decode_status(&encoded).unwrap(), status);
            assert!(decode_status(&encoded[..encoded.len() - 1]).is_err());
        }
    }
}
