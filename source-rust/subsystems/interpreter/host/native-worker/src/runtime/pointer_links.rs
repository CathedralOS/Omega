// Links and compares pointers inside the worker's address space using checked
// `NativeHomeId` and range coordinates rather than host virtual addresses.

use crate::{
    native_provider_runtime::{NativeHomeId, NativeProviderError, NativeProviderProcess},
    wire::{Cursor, Packet, invalid},
    worker::Worker,
};
use std::io;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NativePointerSlot {
    pub home: NativeHomeId, // Must match the active incarnation era.
    pub offset: usize,      // 8-byte aligned offset within `home` holding a pointer word.
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NativePointerTarget {
    pub home: NativeHomeId, // Must match the active incarnation era.
    pub offset: usize,
    pub byte_size: usize, // Extent checked against the mapped home before resolving.
    pub alignment: usize, // Power-of-two alignment checked in both host and worker.
}

impl NativeProviderProcess {
    pub fn link_pointer(
        &mut self,
        slot: NativePointerSlot,
        target: NativePointerTarget,
    ) -> Result<(), NativeProviderError> {
        let packet = self.pointer_packet(5, slot, target)?;
        if !self.exchange(packet)?.is_empty() {
            return Err(invalid("native pointer link reply has a payload").into());
        }
        Ok(())
    }
    pub fn pointer_matches(
        &mut self,
        slot: NativePointerSlot,
        target: NativePointerTarget,
    ) -> Result<bool, NativeProviderError> {
        let packet = self.pointer_packet(6, slot, target)?;
        match self.exchange(packet)?.as_slice() {
            [0] => Ok(false),
            [1] => Ok(true),
            _ => Err(invalid("native pointer comparison reply is malformed").into()),
        }
    }

    pub fn returned_pointer_matches(
        &mut self,
        value: &[u8],
        target: NativePointerTarget,
    ) -> Result<bool, NativeProviderError> {
        if value.len() != 8 || self.faulted || target.home.era != self.era {
            return Err(invalid("returned pointer has no current native incarnation").into());
        }
        self.home(target.home.ordinal)
            .ok_or_else(|| invalid("returned pointer target has no home"))?
            .pointer(target.offset, target.byte_size, target.alignment)?;
        let mut packet = Packet::with_capacity(7, 48);
        packet.bytes(value)?;
        for number in [
            target.home.ordinal,
            target.offset as u64,
            target.byte_size as u64,
            target.alignment as u64,
        ] {
            packet.number(number);
        }
        match self.exchange(packet)?.as_slice() {
            [0] => Ok(false),
            [1] => Ok(true),
            _ => Err(invalid("returned pointer comparison reply is malformed").into()),
        }
    }
    fn pointer_packet(
        &self,
        tag: u8,
        slot: NativePointerSlot,
        target: NativePointerTarget,
    ) -> Result<Packet, NativeProviderError> {
        if self.faulted || slot.home.era != self.era || target.home.era != self.era {
            return Err(
                invalid("native pointer link belongs to another or faulted incarnation").into(),
            );
        }
        self.home(slot.home.ordinal)
            .ok_or_else(|| invalid("native pointer slot has no home"))?
            .pointer(slot.offset, 8, 8)?;
        self.home(target.home.ordinal)
            .ok_or_else(|| invalid("native pointer target has no home"))?
            .pointer(target.offset, target.byte_size, target.alignment)?;
        let mut packet = Packet::with_capacity(tag, 48);
        for number in [
            slot.home.ordinal,
            slot.offset as u64,
            target.home.ordinal,
            target.offset as u64,
            target.byte_size as u64,
            target.alignment as u64,
        ] {
            packet.number(number);
        }
        Ok(packet)
    }
}

impl Worker {
    pub(crate) fn returned_pointer_matches(&self, mut cursor: Cursor<'_>) -> io::Result<Vec<u8>> {
        let actual = cursor.bytes()?;
        if actual.len() != 8 {
            return Err(invalid("returned pointer word has invalid width"));
        }
        let home = cursor.number()?;
        let offset = cursor.usize()?;
        let extent = cursor.usize()?;
        let alignment = cursor.usize()?;
        cursor.finish()?;
        let target = self
            .home(home)
            .ok_or_else(|| invalid("returned pointer target has no mapped home"))?
            .pointer(offset, extent, alignment)?;
        // Compare raw address bytes only; `actual` is an untrusted address
        // selector and is never dereferenced.
        Ok(vec![u8::from(actual == (target as u64).to_le_bytes())])
    }

    pub(crate) fn pointer_link(
        &mut self,
        mut cursor: Cursor<'_>,
        write: bool,
    ) -> io::Result<Vec<u8>> {
        let slot_id = cursor.number()?;
        let slot_offset = cursor.usize()?;
        let target_id = cursor.number()?;
        let target_offset = cursor.usize()?;
        let extent = cursor.usize()?;
        let alignment = cursor.usize()?;
        cursor.finish()?;
        let target = self
            .home(target_id)
            .ok_or_else(|| invalid("native pointer target has no mapped home"))?
            .pointer(target_offset, extent, alignment)?;
        let slot = self
            .home_mut(slot_id)
            .ok_or_else(|| invalid("native pointer slot has no mapped home"))?;
        slot.pointer(slot_offset, 8, 8)?;
        let bytes = (target as u64).to_le_bytes();
        if write {
            slot.write(slot_offset, &bytes)?;
            Ok(Vec::new())
        } else {
            let mut actual = [0; 8];
            slot.read(slot_offset, &mut actual)?;
            Ok(vec![u8::from(actual == bytes)])
        }
    }
}
