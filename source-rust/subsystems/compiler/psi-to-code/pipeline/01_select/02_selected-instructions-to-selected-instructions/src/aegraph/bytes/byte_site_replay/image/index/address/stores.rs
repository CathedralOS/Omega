// Support for `image::index::address`: proves that a masked word-array load
// has one unique guarded increment/decrement store to the same record field
// and no other overlapping memory writes in the function.
use super::super::Update;
use super::{Code, Flow, FlowControl, OpKind, Register, State, Value};
use iced_x86::{InstructionInfoFactory, OpAccess};

impl Flow<'_> {
    pub(super) fn guarded_store(
        &self,
        frame: usize,
        load: usize,
        initial: &State,
        update: Update,
        end: u64,
    ) {
        let paths = self.discover(frame, frame + 1);
        let edges = &paths.edges;
        let offset = self.rows[load].memory_displacement64();
        assert!(offset < end && end <= i64::MAX as u64);
        let mut factory = InstructionInfoFactory::new();
        let mut writes = paths
            .reachable
            .iter()
            .enumerate()
            .filter_map(|(position, &visited)| {
                if !visited {
                    return None;
                }
                let row = self.rows[position];
                // A fixed spill in the local frame is disjoint from the incoming record.
                if row.code() == Code::Mov_rm64_r64
                    && row.op0_kind() == OpKind::Memory
                    && row.memory_base() == Register::RSP
                    && !row.has_segment_prefix()
                    && super::stack_slot(row, row.code()) / 8 < initial.slots.len() as u64
                {
                    return None;
                }
                factory
                    .info(&row)
                    .used_memory()
                    .iter()
                    .any(|access| {
                        if matches!(
                            access.access(),
                            OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
                        ) {
                            return false;
                        }
                        // Compare displacement intervals conservatively across bases.
                        // A signed displacement may start below the record.
                        let width = access.memory_size().size();
                        assert_ne!(width, 0, "unknown write width");
                        let start = i128::from(access.displacement() as i64);
                        start < i128::from(end) && start + width as i128 > i128::from(offset)
                    })
                    .then_some(position)
            });
        let store = writes.next().expect("missing masked store");
        assert!(writes.next().is_none(), "multiple masked stores");
        let write = self.rows[store];
        assert_eq!(write.code(), Code::Mov_rm64_r64);
        assert_eq!(write.op0_kind(), OpKind::Memory);
        assert!(!write.has_segment_prefix());
        assert_eq!(write.memory_index_scale(), 8);
        assert_eq!(write.memory_displacement64(), offset);
        let step = self.prior(store);
        assert_eq!(step.code(), Code::Lea_r64_m);
        assert_eq!(step.op0_register(), write.op1_register());
        assert_eq!(step.memory_index(), Register::None);
        let masked = self.rows[load].op0_register();
        assert_eq!(step.memory_base(), masked);
        let predecessor = |target: usize| {
            let start = edges.partition_point(|edge| edge.0 < target);
            let end = edges.partition_point(|edge| edge.0 <= target);
            assert_eq!(end - start, 1, "unguarded entry to update");
            edges[start].1
        };
        let mut branch = predecessor(store - 1);
        match update {
            Update::Increment => {
                assert_eq!(step.memory_displacement64(), 1);
                assert_eq!(branch + 2, store);
                assert_eq!(self.rows[branch].near_branch_target(), write.next_ip());
            }
            Update::Decrement => {
                assert_eq!(step.memory_displacement64(), u64::MAX);
                let mut start = store - 1;
                let reload = self.rows[branch];
                if reload.code() == Code::Mov_r64_rm64 {
                    assert_eq!(reload.memory_base(), Register::RSP);
                    assert_eq!(reload.op0_register(), write.memory_index());
                    assert_ne!(reload.op0_register(), masked);
                    start = branch;
                    branch = predecessor(start);
                }
                assert_eq!(
                    self.rows[branch].near_branch_target(),
                    self.rows[start].ip()
                );
                let skip = self.rows[branch + 1];
                assert_eq!(skip.flow_control(), FlowControl::UnconditionalBranch);
                assert_eq!(skip.near_branch_target(), write.next_ip());
            }
        }
        assert!(matches!(
            self.rows[branch].code(),
            Code::Jae_rel8_64 | Code::Jae_rel32_64
        ));
        let compare = self.prior(branch);
        assert_eq!(compare.code(), Code::Cmp_rm64_imm8);
        assert_eq!(compare.op0_register(), masked);
        let bound = self.rows[load + 1].immediate8();
        assert_eq!(
            compare.immediate8(),
            if update == Update::Increment {
                bound
            } else {
                1
            }
        );
        let [source, guard, destination] = self.propagate(
            &paths,
            [load, branch - 1, store],
            initial,
            Some((load + 1, store)),
        );
        let read = self.rows[load];
        assert_eq!(
            source.read(read.memory_base()),
            Value::Descriptor,
            "wrong masked base"
        );
        assert_eq!(
            source.read(read.memory_index()),
            Value::ParameterIndex,
            "wrong masked index"
        );
        assert_eq!(guard.read(masked), Value::Masked, "wrong guard input");

        assert_eq!(
            destination.read(write.memory_base()),
            Value::Descriptor,
            "wrong store base"
        );
        assert_eq!(
            destination.read(write.memory_index()),
            Value::ParameterIndex,
            "wrong store index"
        );
    }
}
