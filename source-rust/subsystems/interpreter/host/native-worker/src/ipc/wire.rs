// Bounded length-prefixed framing (`Packet`, `Cursor`, `Geometry`) for the
// private worker IPC channel.

use std::io::{self, Read, Write};
pub(crate) const MAXIMUM_PACKET_BYTES: usize = 16 * 1024 * 1024;
pub trait Duplex: Read + Write {}
impl<T: Read + Write> Duplex for T {}

pub(crate) fn send(stream: &mut dyn Duplex, bytes: &[u8]) -> io::Result<()> {
    if bytes.len() > MAXIMUM_PACKET_BYTES {
        return Err(invalid("worker packet exceeds sponsor's byte budget"));
    }
    stream.write_all(&(bytes.len() as u32).to_le_bytes())?;
    stream.write_all(bytes)?;
    stream.flush()
}
pub(crate) fn receive(stream: &mut dyn Read) -> io::Result<Vec<u8>> {
    let mut length = [0; 4];
    stream.read_exact(&mut length)?;
    let length = u32::from_le_bytes(length) as usize;
    if length == 0 || length > MAXIMUM_PACKET_BYTES {
        return Err(invalid("worker packet has empty or excessive extent"));
    }
    let mut bytes = vec![0; length];
    stream.read_exact(&mut bytes)?;
    Ok(bytes)
}
/// Exchange one bounded frame on a channel the caller already owns.
pub fn exchange(stream: &mut dyn Duplex, bytes: &[u8]) -> io::Result<Vec<u8>> {
    send(stream, bytes)?;
    let mut response = receive(stream)?;
    let (is_ok, payload_len) = {
        let mut cursor = Cursor::new(&response);
        match cursor.byte()? {
            0 => {
                let len = cursor.bytes()?.len();
                cursor.finish()?;
                (true, len)
            }
            1 => return Err(io::Error::other(cursor.text()?.to_owned())),
            _ => return Err(invalid("native worker response is malformed")),
        }
    };
    debug_assert!(is_ok);
    if payload_len == 0 {
        return Ok(Vec::new());
    }
    // Skip the 1-byte status tag and 8-byte payload length in place to reuse the
    // response buffer without a second allocation.
    response.copy_within(9..9 + payload_len, 0);
    response.truncate(payload_len);
    Ok(response)
}

pub(crate) fn invalid(reason: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, reason)
}

pub struct Packet(pub(crate) Vec<u8>);
impl Packet {
    pub fn new(tag: u8) -> Self {
        Self(vec![tag])
    }
    pub fn with_capacity(tag: u8, payload_capacity: usize) -> Self {
        let mut bytes = Vec::with_capacity(payload_capacity.saturating_add(1));
        bytes.push(tag);
        Self(bytes)
    }
    pub(crate) fn byte(&mut self, value: u8) {
        self.0.push(value);
    }
    pub fn number(&mut self, value: u64) {
        self.0.extend_from_slice(&value.to_le_bytes());
    }
    pub fn bytes(&mut self, value: &[u8]) -> io::Result<()> {
        let count =
            u64::try_from(value.len()).map_err(|_| invalid("worker byte extent overflows"))?;
        if self
            .0
            .len()
            .checked_add(value.len())
            .and_then(|n| n.checked_add(8))
            .is_none_or(|n| n > MAXIMUM_PACKET_BYTES)
        {
            return Err(invalid("worker message exceeds sponsor's byte budget"));
        }
        self.number(count);
        self.0.extend_from_slice(value);
        Ok(())
    }
    pub fn append(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
    pub fn text(&mut self, value: &str) -> io::Result<()> {
        self.bytes(value.as_bytes())
    }
}

pub(crate) struct Cursor<'a> {
    bytes: &'a [u8],
    offset: usize, // Current read position; `finish` verifies `offset == bytes.len()`.
}
impl<'a> Cursor<'a> {
    pub(crate) fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, offset: 0 }
    }
    pub(crate) fn take(&mut self, extent: usize) -> io::Result<&'a [u8]> {
        let end = self
            .offset
            .checked_add(extent)
            .ok_or_else(|| invalid("worker byte coordinate overflows"))?;
        let result = self
            .bytes
            .get(self.offset..end)
            .ok_or_else(|| invalid("worker message is truncated"))?;
        self.offset = end;
        Ok(result)
    }
    pub(crate) fn byte(&mut self) -> io::Result<u8> {
        Ok(self.take(1)?[0])
    }
    pub(crate) fn number(&mut self) -> io::Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    pub(crate) fn usize(&mut self) -> io::Result<usize> {
        usize::try_from(self.number()?)
            .map_err(|_| invalid("worker number exceeds host address model"))
    }
    pub(crate) fn bytes(&mut self) -> io::Result<&'a [u8]> {
        let count = self.usize()?;
        self.take(count)
    }
    pub(crate) fn text(&mut self) -> io::Result<&'a str> {
        std::str::from_utf8(self.bytes()?).map_err(|_| invalid("worker text is not UTF-8"))
    }
    pub(crate) fn remaining(&self) -> usize {
        self.bytes.len() - self.offset
    }
    pub(crate) fn finish(self) -> io::Result<()> {
        if self.offset == self.bytes.len() {
            Ok(())
        } else {
            Err(invalid("worker message has trailing bytes"))
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum BorrowGeometry {
    Fixed { extent: usize, alignment: usize }, // Single pointer word (8 bytes, 8-aligned) to a fixed referent.
    ByteView,                                  // `(pointer, length)` pair (16 bytes, 8-aligned).
}

#[derive(Clone, Copy)]
pub(crate) struct Geometry {
    pub(crate) extent: usize, // Carrier byte size; bounded by `MAXIMUM_PACKET_BYTES`.
    pub(crate) alignment: usize, // Power-of-two carrier alignment; bounded by `MAXIMUM_PACKET_BYTES`.
    pub(crate) referent: Option<BorrowGeometry>, // Present when the carrier carries a mapped-home pointer or view.
}
impl Geometry {
    pub(crate) fn write(self, packet: &mut Packet) {
        packet.number(self.extent as u64);
        packet.number(self.alignment as u64);
        match self.referent {
            None => packet.byte(0),
            Some(BorrowGeometry::Fixed { extent, alignment }) => {
                packet.byte(1);
                packet.number(extent as u64);
                packet.number(alignment as u64);
            }
            Some(BorrowGeometry::ByteView) => packet.byte(2),
        }
    }
    pub(crate) fn read(cursor: &mut Cursor<'_>) -> io::Result<Self> {
        let extent = cursor.usize()?;
        let alignment = cursor.usize()?;
        let referent = match cursor.byte()? {
            0 => None,
            1 => Some(BorrowGeometry::Fixed {
                extent: cursor.usize()?,
                alignment: cursor.usize()?,
            }),
            2 => Some(BorrowGeometry::ByteView),
            _ => return Err(invalid("worker borrowed materialization is unknown")),
        };
        if extent > MAXIMUM_PACKET_BYTES
            || !alignment.is_power_of_two()
            || alignment > MAXIMUM_PACKET_BYTES
        {
            return Err(invalid(
                "worker value geometry exceeds the sponsor's native allocation budget",
            ));
        }
        if let Some(BorrowGeometry::Fixed {
            extent: size,
            alignment: align,
        }) = referent
            && (extent != 8
                || alignment != 8
                || size > MAXIMUM_PACKET_BYTES
                || !align.is_power_of_two()
                || align > MAXIMUM_PACKET_BYTES)
        {
            return Err(invalid(
                "worker borrow geometry is outside the native pointer/home budget",
            ));
        }
        if matches!(referent, Some(BorrowGeometry::ByteView)) && (extent != 16 || alignment != 8) {
            return Err(invalid(
                "worker byte view is not an exact pointer/length pair",
            ));
        }
        Ok(Self {
            extent,
            alignment,
            referent,
        })
    }
}
