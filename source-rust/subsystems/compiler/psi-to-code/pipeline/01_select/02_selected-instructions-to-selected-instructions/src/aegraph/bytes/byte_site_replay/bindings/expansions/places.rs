// Support for `bindings::expansions`: verifies selected pointer provenance and
// folded byte-view descriptor loads when a leaf body is expanded into a caller.
use super::{Graph, Input, Mapping, scalar_copy, tag};
use std::sync::Arc;
pub(in crate::aegraph::byte_site_replay) struct Place {
    pub(in crate::aegraph::byte_site_replay) slot: usize, // Leaf structural parameter index
    pub(in crate::aegraph::byte_site_replay) register: u32, // Expected x86-64 `RegisterViewId`
    pub(in crate::aegraph::byte_site_replay) formal: u64, // Leaf formal `PlaceId`
    pub(in crate::aegraph::byte_site_replay) parent: u64, // Helper structural parameter `PlaceId`
    pub(in crate::aegraph::byte_site_replay) home: u64,   // Root caller storage `PlaceId`
    pub(in crate::aegraph::byte_site_replay) writer: u64, // Root caller producing `OperationId`
    pub(in crate::aegraph::byte_site_replay) size: u64,   // Byte size of the root home slot
    pub(in crate::aegraph::byte_site_replay) alignment: u64, // Byte alignment of the root home slot
    pub(in crate::aegraph::byte_site_replay) view: bool,  // True for 16-byte borrowed byte views
    pub(in crate::aegraph::byte_site_replay) image: bool, // True when backed by a read-only `ByteLiteral`
}

pub(super) enum Pointer {
    Input(Arc<str>), // Entry `StructuralParameter` formatted as `origin~binding`
    Copy {
        place: u64,
        source: usize,
        block: usize,
        position: usize,
        operation: Option<u64>,
    },
    Address {
        place: u64,
        block: usize,
        position: usize,
        kind: Arc<str>,
    },
    Load, // Scratch register holding a folded `Load64` / `Load64Frame` descriptor word
}
pub(super) fn pointer(input: &Input, index: usize, declaration: &str) -> Option<Pointer> {
    let register = &input.registers[index];
    if register.definitions != 1 || !register.unsigned_word || register.class != 0 {
        return None;
    }
    let mut fields = declaration.split('~').skip(3);
    let origin = fields.next()?;
    if fields.next()? != "None" {
        return None;
    }
    let binding = fields.next()?;
    if origin.starts_with("StructuralParameter{") && register.producer.is_none() {
        return Some(Pointer::Input(Arc::from(format!("{origin}~{binding}"))));
    }
    let position = register.producer?;
    let row = &input.rows[position];
    if row.writes != [index] || binding != "None" {
        return None;
    }
    if origin
        == format!(
            "InstructionScratch{{instruction:SelectedInstructionId({}),operand:1}}",
            row.id
        )
        && (row.kind.starts_with("Load64{") || row.kind.starts_with("Load64Frame{"))
    {
        return Some(Pointer::Load);
    }
    let place = origin
        .strip_prefix(&format!(
            "AbiTransport{{instruction:SelectedInstructionId({}),place:PlaceId(",
            row.id
        ))?
        .strip_suffix("),byte_offset:0}")?
        .parse()
        .ok()?;
    let block = input.blocks.partition_point(|start| *start <= position) - 1;
    if let Some((source, _)) = scalar_copy(row) {
        return Some(Pointer::Copy {
            place,
            source,
            block,
            position,
            operation: tag(row),
        });
    }
    if !row.reads.is_empty() {
        return None;
    }
    Some(Pointer::Address {
        place,
        block,
        position,
        kind: row.kind.clone(),
    })
}

impl Place {
    fn storage(&self) -> String {
        format!(
            "operation:OperationId({}),place:PlaceId({})",
            self.writer, self.home
        )
    }
    fn address(&self, kind: &str) -> bool {
        let storage = self.storage();
        if self.image {
            return kind == format!("ImageAddress{{reference:ByteLiteral{{{storage}}}}}");
        }
        kind == format!(
            "FrameAddress{{slot:Local(Structural{{{storage}}}),byte_offset:0}}#{}:{}",
            self.size, self.alignment
        )
    }
    fn load(&self, offset: u64) -> Option<String> {
        if !self.view || self.size != 16 || self.alignment != 8 || !matches!(offset, 0 | 8) {
            return None;
        }
        Some(format!(
            "Load64Frame{{slot:Local(Structural{{{}}}),byte_offset:{offset}}}",
            self.storage()
        ))
    }
}
impl Graph {
    // A unique writer must occur on every path to the read.
    fn dominates(&self, writer: usize, reader: usize) -> bool {
        let mut seen = vec![false; self.blocks.len()];
        let mut pending = vec![self.entry];
        while let Some(block) = pending.pop() {
            if std::mem::replace(&mut seen[block], true) || block == writer {
                continue;
            }
            if block == reader {
                return false;
            }
            pending.extend(self.blocks[block].next.iter().flatten().copied());
        }
        seen[writer]
    }

    fn forwarded(&self, destination: usize, setup: usize, expected: &Place) -> Option<()> {
        let Pointer::Copy {
            source,
            place,
            block,
            ..
        } = self.pointers[destination].as_ref()?
        else {
            return None;
        };
        if *place != expected.formal || *block != setup {
            return None;
        }
        let Pointer::Copy {
            source,
            place,
            block,
            position: handoff,
            operation,
        } = self.pointers[*source].as_ref()?
        else {
            return None;
        };
        if *place != expected.parent
            || *operation != self.blocks[setup].tag
            || *block == setup
            || !self.dominates(*block, setup)
        {
            return None;
        }
        let Pointer::Address {
            place,
            block: owner,
            position,
            kind,
        } = self.pointers[*source].as_ref()?
        else {
            return None;
        };
        if *place != expected.home || !expected.address(kind) {
            return None;
        }
        if owner == block {
            if *position >= *handoff {
                return None;
            }
        } else if !self.dominates(*owner, *block) {
            return None;
        }
        Some(())
    }

    pub(super) fn check_places(
        &self,
        candidate: &Graph,
        registers: &Mapping,
        setup: usize,
        initial: &super::Setup,
    ) -> Option<()> {
        let entry = &self.blocks[self.entry];
        let mut copies = initial.scalars.len();
        let mut loads = 0;
        for expected in &initial.places {
            let declaration = format!(
                "StructuralParameter{{place:PlaceId({}),parameter_index:{}}}~Some(RegisterViewId({}))",
                expected.formal, expected.slot, expected.register
            );
            let mut inputs = self.pointers.iter().enumerate().filter(|(_, pointer)| {
                matches!(pointer, Some(Pointer::Input(value)) if value.as_ref() == declaration)
            });
            let (input, _) = inputs.next()?;
            if inputs.next().is_some() {
                return None;
            }
            let mut outputs = 0;
            for &(source, destination) in &entry.moves.as_ref()?.sequential {
                if source != input {
                    continue;
                }
                if !matches!(self.pointers[destination],Some(Pointer::Copy{place,..}) if place==expected.formal)
                {
                    return None;
                }
                candidate.forwarded(registers.forward[destination]?, setup, expected)?;
                outputs += 1;
            }
            let mut offsets = Vec::new();
            for row in &entry.rows {
                if !row.reads.contains(&input) {
                    continue;
                }
                let offset = row
                    .kind
                    .strip_prefix("Load64{byte_offset:")?
                    .strip_suffix('}')?
                    .parse()
                    .ok()?;
                let [result] = row.writes.as_slice() else {
                    return None;
                };
                let mapped = registers.forward[*result]?;
                let kind = expected.load(offset)?;
                if row.reads != [input]
                    || offsets.contains(&offset)
                    || !matches!(self.pointers[*result], Some(Pointer::Load))
                    || !matches!(candidate.pointers[mapped], Some(Pointer::Load))
                    || !candidate.blocks[setup].rows.iter().any(|load| {
                        load.kind.as_ref() == kind
                            && load.reads.is_empty()
                            && load.writes == [mapped]
                    })
                {
                    return None;
                }
                offsets.push(offset);
            }
            // Either the pointer is forwarded once as a single copy, or a
            // 16-byte borrowed view is folded into both 8-byte word loads (0 and 8).
            if !matches!((outputs, offsets.len()), (1, 0) | (0, 2)) {
                return None;
            }
            copies += outputs;
            loads += offsets.len();
        }
        let setup_block = &candidate.blocks[setup];
        if setup_block.moves.as_ref()?.sequential.len() != copies
            || setup_block
                .rows
                .iter()
                .filter(|row| !row.kind.starts_with("MaterializeI64{"))
                .count()
                != loads
        {
            return None;
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Block, Moves, Transfers};
    use super::*;

    #[test]
    fn descriptor_words_and_pointer_storage_keep_their_identity() {
        let mut place = Place {
            slot: 0,
            register: 10,
            formal: 1,
            parent: 2,
            home: 4,
            writer: 3,
            size: 16,
            alignment: 8,
            view: true,
            image: false,
        };
        assert_eq!(
            place.load(0).unwrap(),
            "Load64Frame{slot:Local(Structural{operation:OperationId(3),place:PlaceId(4)}),byte_offset:0}"
        );
        assert_ne!(place.load(8), place.load(0));
        assert!(place.load(16).is_none());
        place.view = false;
        assert!(place.load(0).is_none());
        let frame = "FrameAddress{slot:Local(Structural{operation:OperationId(3),place:PlaceId(4)}),byte_offset:0}#16:8";
        let image =
            "ImageAddress{reference:ByteLiteral{operation:OperationId(3),place:PlaceId(4)}}";
        assert!(place.address(frame));
        assert!(!place.address(image));
        place.image = true;
        assert!(place.address(image));
        assert!(!place.address(frame));
        place.home = 5;
        assert!(!place.address(image));
    }
    #[test]
    fn forwarded_pointer_requires_both_writers_on_every_path() {
        let block = |next| Block {
            moves: Some(Moves::default()),
            transfers: Transfers::default(),
            tag: Some(6),
            next,
            branch: Arc::from(""),
            rows: vec![],
        };
        let place = Place {
            slot: 0,
            register: 10,
            formal: 1,
            parent: 2,
            home: 4,
            writer: 3,
            size: 16,
            alignment: 8,
            view: false,
            image: false,
        };
        let mut graph=Graph{entry:0,blocks:vec![block([Some(1),None]),block([Some(2),None]),block([None,None])],private:vec![],formals:vec![],registers:vec![],pointers:vec![
            Some(Pointer::Address{block:0,position:1,place:4,kind:"FrameAddress{slot:Local(Structural{operation:OperationId(3),place:PlaceId(4)}),byte_offset:0}#16:8".into()}),
            Some(Pointer::Copy{block:1,position:2,place:2,operation:Some(6),source:0}),
            Some(Pointer::Copy{block:2,position:3,place:1,operation:Some(6),source:1})]};
        assert_eq!(graph.forwarded(2, 2, &place), Some(()));
        graph.blocks[0].next[1] = Some(2);
        assert!(graph.forwarded(2, 2, &place).is_none());
        graph.blocks[0].next[1] = None;
        graph.entry = 1;
        assert!(graph.forwarded(2, 2, &place).is_none());
    }
}
