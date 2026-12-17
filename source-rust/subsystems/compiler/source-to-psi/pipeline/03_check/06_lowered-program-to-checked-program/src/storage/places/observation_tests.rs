use super::*;

fn storage_fixture(source: &str) -> crate::lowering::Elaboration {
    let typed = crate::tests::rankings::typed_with_ranking_catalog(source);
    let typed = crate::prepare_fixture(typed);
    let root = typed
        .trees()
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "entry")
        .unwrap()
        .symbol;
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[root],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("lower the storage fixture")
    .program;
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
    else {
        panic!("prepare the storage fixture");
    };
    prepared
        .closure
        .unwrap_or_else(|refusal| panic!("{}", refusal.detail))
}

#[test]
fn borrowed_block_places_must_belong_to_their_parameter_position() {
    let original = storage_fixture(
        "data Point { x: u32; }
         machine entry(point: @Point, again: bool) -> u32 terminates? {
             transition again { true -> entry(point, false), false -> point.x }
         }",
    );
    assert!(matches!(
        crate::judge(Ok(original.clone())).unwrap(),
        crate::RouteVerdict::Accepted(_)
    ));
    for change_block in [false, true] {
        let mut input = original.clone();
        let machine = &mut input.module.machines[0];
        let place = machine
            .structural_places
            .iter_mut()
            .find(|row| matches!(row.kind, StructuralPlaceKind::BlockParameter { .. }))
            .expect("loop entry has a borrowed structural block argument");
        let StructuralPlaceKind::BlockParameter { block, position } = &mut place.kind else {
            unreachable!()
        };
        if change_block {
            *block = BlockId::new(u64::from(u32::MAX)).unwrap();
        } else {
            *position = u32::MAX;
        }
        // The corrupted header is a defect of the lowered module, so the
        // checker refuses it either as unsupported storage flow or as a
        // foreign identity; it never accepts it.
        assert!(
            !matches!(
                crate::judge(Ok(input)),
                Ok(crate::RouteVerdict::Accepted(_))
            ),
            "a borrowed place outside its block header must refuse"
        );
    }
}

#[test]
fn operation_writes_match_the_complete_log_in_order() {
    let input = storage_fixture(
        "data Point [copy] { x: u32; y: u32; }
         machine entry(flag: bool, x: u32) -> u32 {
             let point: Point = Point { x: x, y: 7 };
             match flag { true -> point.x, false -> point.y }
         }",
    );
    let module = &input.module;
    let machine = &module.machines[0];
    let tables = input.tables.machines.get(machine.id).unwrap();
    let graph = Graph::new(machine.id, machine, tables).unwrap();
    let types = tables.values.map(|_, row| row.scalar_type);
    let descriptors = reference_graph(module, machine.id).unwrap();
    let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
        &module.types.structural_types,
        &descriptors,
    );
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let mut storage = Storage::new(
        machine.id,
        machine,
        module,
        &[],
        &graph,
        tables,
        &types,
        &type_index,
        &mut references,
    )
    .unwrap();
    let mut counts = Vec::new();
    for operation in machine.operations() {
        let writes = storage.operation_writes(operation.id).unwrap();
        let expected = storage
            .log
            .iter()
            .filter(|row| row.operation == operation.id);
        assert!(
            writes
                .iter()
                .map(std::ptr::from_ref)
                .eq(expected.map(std::ptr::from_ref))
        );
        counts.push(writes.len());
    }
    assert!(counts.contains(&0));
    assert!(counts.iter().any(|&count| count > 1));

    check_root_replacements(&mut storage, machine);
}

fn check_root_replacements(storage: &mut Storage<'_>, machine: &TerminalMachine) {
    // Compare both phases of backing resolution on the same logical binding.
    // A later field write and a vacancy must not move the replacement point.
    let first = &storage.log[0];
    let root = first.destination.root;
    let block = first.block;
    let operation = first.operation;
    let binding = Lineage {
        root,
        segments: Vec::new(),
    };
    let write = |position, segments, stored| Logged {
        block,
        operation,
        position,
        destination: Lineage { root, segments },
        backing: Backing::direct(binding.clone()),
        stored,
    };
    storage.forming().last_root_writes = None;
    storage.forming().log = vec![
        write(1, vec![], Stored::Established),
        write(3, vec![], Stored::Established),
        write(4, vec![Segment::FixedIndex(0)], Stored::Established),
        write(5, vec![], Stored::Vacated),
    ];
    let check = |storage: &Storage<'_>| {
        for other in &machine.blocks {
            for after in 0..=5 {
                assert_eq!(
                    storage.root_replaced_after(other.id, root, after),
                    other.id == block && after < 3,
                );
            }
        }
    };
    check(storage);
    storage.index_reaching_writes();
    check(storage);
}

#[test]
fn whole_array_initialization_preserves_partial_vacancies_and_aliasing() {
    check_partial_array_storage(
        "machine entry(cells: @mutable [u64; 4], spare: @mutable [u64; 4], index: u64) -> u64 requires index < 4 {
            cells[1] = 5;
            cells[index] = 7;
            cells[2]
        }",
    );
    check_partial_array_storage(
        "data Kind [copy] { case Empty; case Entry(value: u64); }
         data Cell [copy] { kind: Kind; value: u64; }
         machine entry(cells: @mutable [Cell; 4], spare: @mutable [Cell; 4], index: u64) -> u64 requires index < 4 {
             cells[2].kind = Kind::Entry { value: 3 };
             cells[1].value = 5;
             cells[index].value = 7;
             cells[2].value
         }",
    );
}

fn check_partial_array_storage(source: &str) {
    let input = storage_fixture(source);
    let module = &input.module;
    let machine = module
        .machines
        .iter()
        .find(|machine| {
            !machine.structural_parameters.is_empty()
                && machine.operations().any(|operation| {
                    operation
                        .kind
                        .structural_projections()
                        .iter()
                        .any(|projection| {
                            projection
                                .path
                                .iter()
                                .any(|step| step.runtime_index().is_some())
                        })
                })
        })
        .expect("the array writer");
    let tables = input.tables.machines.get(machine.id).unwrap();
    let graph = Graph::new(machine.id, machine, tables).unwrap();
    let types = tables.values.map(|_, row| row.scalar_type);
    let descriptors = reference_graph(module, machine.id).unwrap();
    let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
        &module.types.structural_types,
        &descriptors,
    );
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let mut storage = Storage::new(
        machine.id,
        machine,
        module,
        &[],
        &graph,
        tables,
        &types,
        &type_index,
        &mut references,
    )
    .unwrap();

    let array = Lineage {
        root: machine.structural_parameters[0].place,
        segments: Vec::new(),
    };
    // Whole storage proves the contents of the scalar or record array at
    // once. The field-level checks below still see a later vacancy.
    let mut checked_arrays = Vec::new();
    let encountered_leaf = storage
        .any_leaf(
            &array,
            Construct::Machine,
            &mut (),
            |_, place| {
                checked_arrays.push(place.clone());
                true
            },
            |_, _| Ok(true),
        )
        .unwrap();
    assert_eq!(checked_arrays.as_slice(), std::slice::from_ref(&array));
    assert!(!encountered_leaf);

    // A matching leaf ends semantic queries even when the element has
    // several fields and later array cells still have to be walked.
    let mut visits = 0;
    let found = storage
        .any_leaf(
            &array,
            Construct::Machine,
            &mut (),
            |_, _| false,
            |_, place| {
                assert_eq!(visits, 0);
                visits += 1;
                Ok(matches!(
                    place.segments.first(),
                    Some(Segment::FixedIndex(0))
                ))
            },
        )
        .unwrap();
    assert!(found);
    assert_eq!(visits, 1);
    let stores: Vec<_> = storage
        .log
        .iter()
        .enumerate()
        .filter_map(|(index, row)| {
            (row.destination.root == array.root
                && !row.destination.segments.is_empty()
                && matches!(row.stored, Stored::Value(_)))
            .then_some(index)
        })
        .collect();
    let [first, second] = stores.as_slice() else {
        panic!("expected both indexed stores")
    };
    let point = ProgramPoint::AfterOperation(storage.log[*second].operation);
    fn available<'a>(
        storage: &Storage<'a>,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        array: &Lineage,
        point: ProgramPoint,
    ) -> Checked<()> {
        let at = storage.graph.locate(point).unwrap();
        storage
            .judged(
                references,
                tables,
                std::slice::from_ref(array),
                &[],
                at,
                Touching::Whole,
                point,
                Construct::Machine,
            )
            .unwrap()
            .map(drop)
    }
    assert!(available(&storage, &mut references, tables, &array, point).is_ok());

    // Transfer an initialized cell from another lender. Its descendants
    // remain available, including unmodified neighbors in the destination.
    let mut source_cell = storage.log[*first].destination.clone();
    source_cell.root = machine.structural_parameters[1].place;
    let scalar_store = std::mem::replace(
        &mut storage.forming().log[*second].stored,
        Stored::Moved(source_cell),
    );
    fn whole<'a>(
        storage: &Storage<'a>,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        array: &Lineage,
        point: ProgramPoint,
    ) -> bool {
        let mut budget = storage.initialization_budget();
        budget.initialization = Initialization::WholeArray;
        budget.used = Some(point);
        storage
            .reaching(
                references,
                tables,
                Asked::Contents(array),
                storage.graph.locate(point).unwrap(),
                &mut budget,
                Construct::Machine,
            )
            .unwrap()
            != Reached::Unestablished
    }
    assert!(whole(&storage, &mut references, tables, &array, point));

    // One cell is moved out. A write through another evaluated index
    // cannot re-establish all cells of the array unless it names that cell.
    let mut moved = storage.log[*first].destination.clone();
    moved.segments[0] = Segment::FixedIndex(1);
    storage.forming().log[*first].backing = Backing::direct(moved.clone());
    storage.forming().log[*first].destination = moved.clone();
    storage.forming().log[*first].stored = Stored::Vacated;
    // The independent whole-array origin is insufficient after a vacancy,
    // even when a later transfer has an available source.
    assert!(!whole(&storage, &mut references, tables, &array, point));
    storage.forming().log[*second].stored = Stored::Moved(moved.clone());
    assert!(
        !storage
            .partial_write_preserves_initialization(
                &mut references,
                tables,
                &storage.log[*second],
                0,
                Construct::Machine,
            )
            .unwrap()
    );
    storage.forming().log[*second].stored = scalar_store;
    let refused = available(&storage, &mut references, tables, &array, point).unwrap_err();
    assert_eq!(refused.reason, RefusalReason::Unestablished);

    // Exact restoration can succeed via the ordinary per-element walk.
    storage.forming().log[*second].backing = Backing::direct(moved.clone());
    storage.forming().log[*second].destination = moved;
    assert!(available(&storage, &mut references, tables, &array, point).is_ok());

    // A write through a captured reference can reach either lender. The
    // two single-root inquiries and the unresolved family must see the
    // same ordered writes as the independently derived operation log.
    let spare = Lineage {
        root: machine.structural_parameters[1].place,
        segments: Vec::new(),
    };
    let origins = [array.root, spare.root]
        .map(
            |source| terminal_semantics::descriptor_results::DescriptorCallOrigin::Argument {
                source,
                projection: terminal_semantics::borrowed_storage::Projection::new(&[]),
            },
        )
        .to_vec();
    let captured = storage
        .captured_backing(&array, &[], origins, None, Construct::Machine)
        .unwrap();
    storage.forming().log[*second].backing = captured.clone();
    storage.index_reaching_writes();
    let row = &storage.log[*second];
    for watched in [Backing::direct(array), Backing::direct(spare), captured] {
        for at in [row.position - 1, row.position] {
            let expected: Vec<_> = storage
                .log
                .iter()
                .enumerate()
                .filter_map(|(id, write)| {
                    (write.block == row.block
                        && write.position <= at
                        && overlap(&Default::default(), &watched, &write.backing))
                    .then_some(id)
                })
                .collect();
            let mut actual: Vec<_> = storage
                .reaching_writes_rev(row.block, at, &watched)
                .filter_map(|(id, write)| {
                    overlap(&Default::default(), &watched, &write.backing).then_some(id)
                })
                .collect();
            actual.reverse();
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn indexed_store_correspondence_expires_with_its_selector_entry() {
    let source = r#"
data Placement requires count <= 16 { count: u64; }
data Plan { placements: [Placement; 2]; }
machine entry(plan: @mutable Plan, index: u64) -> u64 requires index < 2 {
let selected: u64 = index + 0;
plan.placements[selected].count = 1;
plan.placements[selected].count
}
"#;
    let input = storage_fixture(source);
    let module = &input.module;
    let machine = module
        .machines
        .iter()
        .find(|machine| {
            machine.operations().any(|operation| {
                operation
                    .kind
                    .structural_projections()
                    .iter()
                    .any(|projection| {
                        projection
                            .path
                            .iter()
                            .any(|step| step.runtime_index().is_some())
                    })
            })
        })
        .expect("an actual indexed machine");
    let tables = input.tables.machines.get(machine.id).unwrap();
    let graph = Graph::new(machine.id, machine, tables).unwrap();
    let types = tables.values.map(|_, row| row.scalar_type);
    let descriptor_graph = reference_graph(module, machine.id).unwrap();
    let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
        &module.types.structural_types,
        &descriptor_graph,
    );
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let storage = Storage::new(
        machine.id,
        machine,
        module,
        &[],
        &graph,
        tables,
        &types,
        &type_index,
        &mut references,
    )
    .unwrap();
    let (operation, leaf) = machine
        .operations()
        .find_map(|operation| {
            let leaf = storage.read_leaf(operation).unwrap()?;
            leaf.segments
                .iter()
                .any(|step| matches!(step, Segment::RuntimeIndex { .. }))
                .then_some((operation, leaf))
        })
        .expect("the source reads the selected count");
    let selector = leaf
        .segments
        .iter()
        .find_map(|step| {
            if let Segment::RuntimeIndex { selector } = step {
                Some(*selector)
            } else {
                None
            }
        })
        .unwrap();
    let ValueOrigin::Operation(definition) = tables.values.get(selector).unwrap().origin else {
        panic!("the selected index must retain its evaluated operation");
    };
    let owner = graph
        .locate(ProgramPoint::AfterOperation(definition))
        .unwrap()
        .0;
    let (block, after) = graph
        .locate(ProgramPoint::AfterOperation(operation.id))
        .unwrap();
    let row = storage
        .log
        .iter()
        .find(|row| row.destination == leaf && matches!(row.stored, Stored::Value(_)))
        .unwrap();
    let Stored::Value(written) = row.stored else {
        unreachable!()
    };
    let backing = storage
        .backing(
            &mut references,
            &leaf,
            block,
            after - 1,
            Construct::Operation(operation.id),
        )
        .unwrap();
    assert!(
        !row.backing.definitely_contains(&backing),
        "physical containment must still require a captured selector"
    );
    let mut trace = storage.snapshot_budget();
    trace.used = Some(ProgramPoint::AfterOperation(operation.id));
    let current = storage
        .reaching(
            &mut references,
            tables,
            Asked::Contents(&leaf),
            (block, after - 1),
            &mut trace,
            Construct::Operation(operation.id),
        )
        .unwrap();
    assert_eq!(current, Reached::Value(written));
    assert!(trace.selector_entries.contains(&owner));

    // Retire the entry after discovery as a different equation branch can
    // do. Reusing the completed query must not preserve the earlier seed.
    trace.crossed_entries.mark_crossed(index(owner.get()));
    let stale = storage
        .reaching(
            &mut references,
            tables,
            Asked::Contents(&leaf),
            (block, after - 1),
            &mut trace,
            Construct::Operation(operation.id),
        )
        .unwrap();
    assert_ne!(
        stale,
        Reached::Value(written),
        "re-entry cannot reuse the old selector evaluation"
    );

    let mut before_definition = storage.snapshot_budget();
    before_definition.used = Some(ProgramPoint::BlockEntry(owner));
    assert!(
        storage
            .stored_scalar_suffix(
                tables,
                row,
                &backing,
                &mut before_definition,
                Construct::Operation(operation.id)
            )
            .unwrap()
            .is_none(),
        "a selector cannot justify a use before its definition"
    );

    let mut missing = tables.clone();
    missing.values.get_mut(selector).unwrap().origin = ValueOrigin::MachineResult;
    let mut unknown = storage.snapshot_budget();
    unknown.used = Some(ProgramPoint::AfterOperation(operation.id));
    assert!(
        storage
            .stored_scalar_suffix(
                &missing,
                row,
                &backing,
                &mut unknown,
                Construct::Operation(operation.id)
            )
            .unwrap()
            .is_none(),
        "an executable selector must retain its real definition"
    );
}

#[test]
fn a_recaptured_index_cannot_identify_a_previous_iterations_cell() {
    let input = storage_fixture(include_str!(
        "../../../tests/fixtures/ownership/run/recaptured_index/main.omg"
    ));
    let module = &input.module;
    let mut compared = false;
    for machine in &module.machines {
        let tables = input.tables.machines.get(machine.id).unwrap();
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let types = tables.values.map(|_, row| row.scalar_type);
        let descriptor_graph = reference_graph(module, machine.id).unwrap();
        let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            &descriptor_graph,
        );
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let storage = Storage::new(
            machine.id,
            machine,
            module,
            &[],
            &graph,
            tables,
            &types,
            &type_index,
            &mut references,
        )
        .unwrap();
        for block in &machine.blocks {
            let mut reads = Vec::new();
            for (before, operation) in block.operations.iter().enumerate() {
                let Some(leaf) = storage.read_leaf(operation).unwrap() else {
                    continue;
                };
                let address = storage
                    .backing(
                        &mut references,
                        &leaf,
                        block.id,
                        before,
                        Construct::Operation(operation.id),
                    )
                    .unwrap();
                if address.possible_regions().any(|r| {
                    r.segments
                        .iter()
                        .any(|s| matches!(s, Segment::RuntimeIndex { .. }))
                }) {
                    reads.push(address);
                }
            }
            if let [saved, fresh] = reads.as_slice() {
                for old in saved.captured_regions().filter(|p| p.place == fresh.place) {
                    compared = true;
                    assert!(
                        !old.same_single_region(fresh),
                        "a new iteration selected another cell"
                    );
                    assert!(
                        overlap(&Default::default(), &old, fresh),
                        "both captures can still reach the array"
                    );
                    let crossed = CrossedEntries::new(graph.block_count());
                    assert_eq!(old.relative_suffix(fresh, &crossed), None);
                    assert_eq!(fresh.relative_suffix(fresh, &crossed), Some(&[][..]));
                }
            }
        }
    }
    assert!(
        compared,
        "the saved and fresh reads must reach the recurring capture"
    );
}

#[test]
fn a_copy_trace_scans_its_blocks_and_preserves_every_arrival() {
    let mut source = String::from("data Point { x: u32; y: u32; }\n");
    let count = 12;
    for step in 0..count {
        let next = step + 1;
        source.push_str(&format!(
            "machine hop{step}(p: Point, choose: bool) -> u32 terminates? {{\n\
             transition choose {{ true -> left{step}(p, choose), false -> right{step}(p, choose) }}\n\
             }}\n\
             machine left{step}(p: Point, choose: bool) -> u32 terminates? {{ hop{next}(p, choose) }}\n\
             machine right{step}(p: Point, choose: bool) -> u32 terminates? {{ hop{next}(p, choose) }}\n"
        ));
    }
    source.push_str(&format!("machine hop{count}(p: Point, choose: bool) -> u32 terminates? {{ transition choose {{ true -> p.x, false -> hop0(p, choose) }} }}\n"));
    let typed = crate::prepare_fixture(crate::tests::rankings::typed_with_ranking_catalog(&source));
    let entry = typed
        .trees()
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "hop0")
        .unwrap()
        .symbol;
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::lowering::Compilation {
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            calling: None,
            providers: None,
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("fixture must lower to checker input")
    .program;
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
    else {
        panic!("reconvergence must prepare");
    };
    let input = prepared
        .closure
        .unwrap_or_else(|error| panic!("{}", error.detail));
    let module = &input.module;
    let machine = module
        .machines
        .iter()
        .find(|machine| {
            machine.operations().any(|operation| {
                matches!(
                    operation.kind,
                    OperationKind::ScalarStructuralField { .. }
                        | OperationKind::PrimitiveScalarRead { .. }
                )
            })
        })
        .unwrap();
    let tables = input.tables.machines.get(machine.id).unwrap();
    let graph = Graph::new(machine.id, machine, tables).unwrap();
    let types = tables.values.map(|_, row| row.scalar_type);
    let descriptor_graph = reference_graph(module, machine.id).unwrap();
    let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
        &module.types.structural_types,
        &descriptor_graph,
    );
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let mut storage = Storage::new(
        machine.id,
        machine,
        module,
        &[],
        &graph,
        tables,
        &types,
        &type_index,
        &mut references,
    )
    .unwrap();
    let operation = machine
        .operations()
        .find(|operation| storage.read_leaf(operation).unwrap().is_some())
        .expect("final field read");
    let leaf = storage.read_leaf(operation).unwrap().unwrap();
    let (block, after) = graph
        .locate(ProgramPoint::AfterOperation(operation.id))
        .unwrap();
    let mut trace = storage.budget();
    let reached = storage
        .reaching(
            &mut references,
            tables,
            Asked::Contents(&leaf),
            (block, after - 1),
            &mut trace,
            Construct::Operation(operation.id),
        )
        .unwrap();
    assert_eq!(reached, Reached::Established(1));
    let row_budget = storage.log.len() * graph.block_count();
    assert!(
        trace.scanned_rows <= row_budget,
        "exact contents revisited reconverging copy equations: {} rows, budget {row_budget}",
        trace.scanned_rows,
    );

    // Initialization must check every incoming value, but reconverging
    // copies must not multiply the work with every alternative path.
    let mut initialization = storage.initialization_budget();
    let initialized = storage
        .reaching(
            &mut references,
            tables,
            Asked::Contents(&leaf),
            (block, after - 1),
            &mut initialization,
            Construct::Operation(operation.id),
        )
        .unwrap();
    assert!(!matches!(
        initialized,
        Reached::Unestablished | Reached::Cycle
    ));
    eprintln!(
        "COPY_TRACE full_rows={} initialization_rows={} polynomial_row_budget={row_budget}",
        trace.scanned_rows, initialization.scanned_rows,
    );
    assert!(
        initialization.scanned_rows <= row_budget,
        "initialization revisited reconverging copy equations: {} rows, budget {row_budget}",
        initialization.scanned_rows,
    );

    let row_index = storage
        .log
        .iter()
        .position(|row| {
            row.block != graph.entry()
                && row.backing.place.segments.is_empty()
                && matches!(&row.stored, Stored::Moved(source) if source.segments.is_empty())
        })
        .expect("a branch copies its formal");
    let destination = storage.log[row_index].backing.clone();
    // One arrival transfers just the leaf. Its initial contents are the
    // same, but it carries no evidence for a newly enclosing record.
    let mut projected = destination.place.clone();
    projected.segments.extend_from_slice(&leaf.segments);
    storage.log[row_index].backing = Backing::direct(projected);
    if let Stored::Moved(source) = &mut storage.forming().log[row_index].stored {
        source.segments.extend_from_slice(&leaf.segments);
    }
    for initialization_only in [false, true] {
        let mut shallower = if initialization_only {
            storage.initialization_budget()
        } else {
            storage.budget()
        };
        let reached = storage
            .reaching(
                &mut references,
                tables,
                Asked::Contents(&leaf),
                (block, after - 1),
                &mut shallower,
                Construct::Operation(operation.id),
            )
            .unwrap();
        if initialization_only {
            assert!(!matches!(reached, Reached::Unestablished | Reached::Cycle));
        } else {
            assert_eq!(reached, Reached::Established(0));
        }
    }
    storage.log[row_index].backing = destination;

    // That same arrival now supplies no contents. A valid sibling arrival
    // cannot establish the joined value on its behalf.
    storage.log[row_index].stored = Stored::Vacated;
    for mut missing in [storage.budget(), storage.initialization_budget()] {
        assert_eq!(
            storage
                .reaching(
                    &mut references,
                    tables,
                    Asked::Contents(&leaf),
                    (block, after - 1),
                    &mut missing,
                    Construct::Operation(operation.id)
                )
                .unwrap(),
            Reached::Unestablished
        );
    }

    // Disconnect the invocation's incoming edges from the equation graph.
    // Keep their identities so each cleanup still names its actual source.
    // The remaining backedges can carry contents but cannot initialize them.
    let mut unseeded = tables.clone();
    for (_, edge) in unseeded.edges.iter_mut() {
        if edge.source == graph.entry()
            && matches!(
                edge.destination,
                terminal_check_tables::edges::Destination::Block(_)
            )
        {
            edge.destination = terminal_check_tables::edges::Destination::Return;
        }
    }
    let cyclic_graph = Graph::new(machine.id, machine, &unseeded).unwrap();
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let storage = Storage::new(
        machine.id,
        machine,
        module,
        &[],
        &cyclic_graph,
        &unseeded,
        &types,
        &type_index,
        &mut references,
    )
    .expect("the unseeded graph has its own incoming bindings");
    for mut cycle in [storage.budget(), storage.initialization_budget()] {
        assert_eq!(
            storage
                .reaching(
                    &mut references,
                    &unseeded,
                    Asked::Contents(&leaf),
                    (block, after - 1),
                    &mut cycle,
                    Construct::Operation(operation.id)
                )
                .unwrap(),
            Reached::Unestablished
        );
    }
}

#[test]
fn a_saved_slice_cannot_use_a_later_iterations_endpoints() {
    let source = r#"
machine walk<'a>(bytes: @'a [u8], saved: @'a [u8], count: u64, first: bool) terminates? {
let fresh: @'a [u8] = bytes[0..count];
transition first {
    true -> inspect(bytes, fresh, count, fresh),
    false -> inspect(bytes, saved, count, fresh)
}
}
machine inspect<'a>(bytes: @'a [u8], saved: @'a [u8], count: u64, fresh: @'a [u8]) terminates? {
let current: u64 = fresh.length;
let previous: u64 = saved.length;
transition count > 1 {
    true -> walk(bytes, saved, count - 1, false),
    false -> done()
}
machine done() {}
}
machine entry() terminates? {
let bytes: [u8; 3] = [11, 22, 33];
walk(@bytes[..], @bytes[..], 3, true);
}
"#;
    let input = storage_fixture(source);
    let module = &input.module;
    let machine = module
        .machines
        .iter()
        .find(|machine| {
            machine.operations().any(|operation| {
                matches!(operation.kind, OperationKind::ByteSequenceSubslice { .. })
            })
        })
        .unwrap();
    let producer = machine
        .operations()
        .find(|operation| matches!(operation.kind, OperationKind::ByteSequenceSubslice { .. }))
        .unwrap()
        .id;
    let tables = input.tables.machines.get(machine.id).unwrap();
    let graph = Graph::new(machine.id, machine, tables).unwrap();
    let types = tables.values.map(|_, row| row.scalar_type);
    let descriptor_graph = reference_graph(module, machine.id).unwrap();
    let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
        &module.types.structural_types,
        &descriptor_graph,
    );
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let storage = Storage::new(
        machine.id,
        machine,
        module,
        &[],
        &graph,
        tables,
        &types,
        &type_index,
        &mut references,
    )
    .unwrap();
    let mut current = 0;
    let mut saved = 0;
    let mut observations = Vec::new();
    for operation in machine.operations() {
        if !matches!(operation.kind, OperationKind::ByteSequenceLength { .. }) {
            continue;
        }
        let point = ProgramPoint::AfterOperation(operation.id);
        if !graph
            .dominates(ProgramPoint::AfterOperation(producer), point)
            .unwrap()
        {
            continue;
        }
        let leaf = storage.read_leaf(operation).unwrap().unwrap();
        let (block, after) = graph.locate(point).unwrap();
        // This query follows the underlying producer. Ordinary reads
        // instead retain their distinct block-entry snapshot identities.
        let mut trace = storage.budget();
        let reached = storage
            .reaching(
                &mut references,
                tables,
                Asked::Contents(&leaf),
                (block, after - 1),
                &mut trace,
                Construct::Operation(operation.id),
            )
            .unwrap();
        let extent = storage
            .extent_contents(
                &mut references,
                tables,
                producer,
                point,
                operation.result.scalar_ref().unwrap().scalar_type,
                &trace,
            )
            .unwrap();
        if observations.len() < 8 {
            observations.push((
                operation.id,
                reached,
                storage.current_extent(producer, &trace).unwrap(),
                extent.is_some(),
            ));
        }
        if storage.current_extent(producer, &trace).unwrap() && reached == Reached::Extent(producer)
        {
            assert!(
                extent.is_some(),
                "the current slice keeps its actual endpoints"
            );
            current += 1;
        } else if !storage.current_extent(producer, &trace).unwrap() {
            assert!(
                extent.is_none(),
                "the saved slice must not borrow today's endpoint values"
            );
            saved += 1;
        }
    }
    assert!(
        current > 0,
        "the current descriptor must be exercised: machine {:?}, producer {:?}, observations {:?}",
        machine.id,
        producer,
        observations
    );
    assert!(
        saved > 0,
        "the descriptor captured before the backedge must be exercised"
    );
}

#[test]
fn block_entry_snapshots_keep_arrivals_sound_across_vacated_single_and_merged_paths() {
    let prepare_storage = |source: &str| {
        let typed =
            crate::prepare_fixture(crate::tests::rankings::typed_with_ranking_catalog(source));
        let root = typed
            .trees()
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "entry")
            .unwrap()
            .symbol;
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[root],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program;
        let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
        else {
            panic!("the block-entry snapshot test must prepare");
        };
        prepared
            .closure
            .unwrap_or_else(|error| panic!("{}", error.detail))
    };

    // Acyclic match join: merged distinct arrivals fall back to the
    // block-entry snapshot, a single upstream value survives, and an
    // uninitialized path still fails closed.
    let acyclic = prepare_storage(
        r#"
data Point { x: u32; y: u32; }
domain Point::Small requires self.x < 100u32;
machine entry(choose: bool, v: u32) -> u32 requires v < 50u32 {
let raw: Point = match choose {
    true -> Point { x: v, y: 0u32 },
    false -> Point { x: 7u32, y: 0u32 }
};
let p: Point in Small = raw as +Small;
let plain: Point = p as -Small;
plain.x
}
"#,
    );
    {
        let module = &acyclic.module;
        let machine = &module.machines[0];
        let tables = acyclic.tables.machines.get(machine.id).unwrap();
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let types = tables.values.map(|_, row| row.scalar_type);
        let descriptor_graph = reference_graph(module, machine.id).unwrap();
        let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            &descriptor_graph,
        );
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let mut storage = Storage::new(
            machine.id,
            machine,
            module,
            &[],
            &graph,
            tables,
            &types,
            &type_index,
            &mut references,
        )
        .unwrap();
        let operation = machine
            .operations()
            .find(|operation| storage.read_leaf(operation).unwrap().is_some())
            .expect("join reads p.x");
        let leaf = storage.read_leaf(operation).unwrap().unwrap();
        let (block, after) = graph
            .locate(ProgramPoint::AfterOperation(operation.id))
            .unwrap();
        assert!(!graph.in_cycle(block).unwrap());

        let mut snapshot = storage.snapshot_budget();
        let reached = storage
            .reaching(
                &mut references,
                tables,
                Asked::Contents(&leaf),
                (block, after - 1),
                &mut snapshot,
                Construct::Operation(operation.id),
            )
            .unwrap();
        let Reached::Value(entry_value) = reached else {
            panic!("merged initialized arrivals must expose the block-entry snapshot: {reached:?}");
        };
        assert!(matches!(
            tables.values.get(entry_value).unwrap().origin,
            ValueOrigin::StorageContent { after: None, .. }
        ));
        assert!(
            storage
                .read_premises(&mut references, tables, operation)
                .unwrap()
                .is_empty(),
            "locally constructed values arriving at a block parameter are not inter-machine boundary contents"
        );

        let x_writes: Vec<usize> = storage
            .log
            .iter()
            .enumerate()
            .filter_map(|(pos, row)| {
                (row.backing.place.segments == leaf.segments
                    && matches!(row.stored, Stored::Value(_)))
                .then_some(pos)
            })
            .collect();
        assert_eq!(x_writes.len(), 2, "both branches initialize Point.x");
        let Stored::Value(shared_value) = storage.log[x_writes[0]].stored else {
            unreachable!()
        };
        let saved_second = std::mem::replace(
            &mut storage.forming().log[x_writes[1]].stored,
            Stored::Value(shared_value),
        );
        let mut single = storage.snapshot_budget();
        assert_eq!(
            storage
                .reaching(
                    &mut references,
                    tables,
                    Asked::Contents(&leaf),
                    (block, after - 1),
                    &mut single,
                    Construct::Operation(operation.id),
                )
                .unwrap(),
            Reached::Value(shared_value)
        );

        storage.log[x_writes[1]].stored = Stored::Vacated;
        for mut trace in [
            storage.snapshot_budget(),
            storage.provenance_budget(),
            storage.budget(),
            storage.initialization_budget(),
        ] {
            assert_eq!(
                storage
                    .reaching(
                        &mut references,
                        tables,
                        Asked::Contents(&leaf),
                        (block, after - 1),
                        &mut trace,
                        Construct::Operation(operation.id),
                    )
                    .unwrap(),
                Reached::Unestablished
            );
        }
        storage.log[x_writes[1]].stored = saved_second;
    }

    // Cyclic head: even with a single upstream write, a cycle member uses
    // its entry snapshot so inferred and declared head contracts apply,
    // while initialization checks still refuse a vacated arrival.
    let cyclic = prepare_storage(
        r#"
data Point requires self.x < 100u32 { x: u32; y: u32; }
machine entry(choose: bool, v: u32) -> u32 requires v < 50u32 terminates? {
transition { _ -> blocks? left(choose, v) }
machine left(choose: bool, v: u32) -> u32 terminates? {
    transition { _ -> blocks? step(Point { x: v, y: 0u32 }, choose, v) }
}
machine step(p: Point, choose: bool, v: u32) -> u32 terminates? {
    let found: u32 = p.x;
    transition choose {
        true -> found,
        false -> blocks? left(choose, v)
    }
}
}
"#,
    );
    {
        let module = &cyclic.module;
        let machine = module
            .machines
            .iter()
            .find(|machine| {
                machine.operations().any(|operation| {
                    matches!(
                        operation.kind,
                        OperationKind::ScalarStructuralField { .. }
                            | OperationKind::PrimitiveScalarRead { .. }
                    )
                })
            })
            .unwrap();
        let tables = cyclic.tables.machines.get(machine.id).unwrap();
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let types = tables.values.map(|_, row| row.scalar_type);
        let descriptor_graph = reference_graph(module, machine.id).unwrap();
        let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            &descriptor_graph,
        );
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let mut storage = Storage::new(
            machine.id,
            machine,
            module,
            &[],
            &graph,
            tables,
            &types,
            &type_index,
            &mut references,
        )
        .unwrap();
        let operation = machine
            .operations()
            .find(|operation| storage.read_leaf(operation).unwrap().is_some())
            .expect("step reads p.x");
        let leaf = storage.read_leaf(operation).unwrap().unwrap();
        let (block, after) = graph
            .locate(ProgramPoint::AfterOperation(operation.id))
            .unwrap();
        assert!(graph.in_cycle(block).unwrap());
        let mut snapshot = storage.snapshot_budget();
        let Reached::Value(entry_value) = storage
            .reaching(
                &mut references,
                tables,
                Asked::Contents(&leaf),
                (block, after - 1),
                &mut snapshot,
                Construct::Operation(operation.id),
            )
            .unwrap()
        else {
            panic!("a cyclic head must expose its block-entry snapshot");
        };
        assert!(matches!(
            tables.values.get(entry_value).unwrap().origin,
            ValueOrigin::StorageContent { after: None, .. }
        ));

        let x_write = storage
            .log
            .iter()
            .position(|row| {
                row.backing.place.segments == leaf.segments
                    && matches!(row.stored, Stored::Value(_))
            })
            .unwrap();
        storage.log[x_write].stored = Stored::Vacated;
        let mut init = storage.initialization_budget();
        assert_eq!(
            storage
                .reaching(
                    &mut references,
                    tables,
                    Asked::Contents(&leaf),
                    (block, after - 1),
                    &mut init,
                    Construct::Operation(operation.id),
                )
                .unwrap(),
            Reached::Unestablished
        );
    }
}

#[test]
fn fixed_array_callee_window_reborrow_and_duplicate_conjuncts_stay_canonical() {
    let elaboration = storage_fixture(
        "data Item {
             id: [u8; 8];
             len: u64;
         }
         data Catalog {
             items: [Item; 4];
             count: u64;
         }
         data Choice {
             case Empty;
             case Full(payload: [u8; 64]);
         }
         machine get_item(c: @Catalog, pos: u64) -> @Item
             requires pos < 4 && pos < 4 && pos < c.count
         {
             (@c.items[pos])
         }
         machine get_id(item: @Item) -> @[u8] {
             transition item.len <= 8 {
                 true -> (@item.id[0..item.len]),
                 _ -> (@item.id[0..8])
             }
         }
         machine check_id(s: @[u8]) -> bool {
             (s.length > 0)
         }
         machine dup_bound(x: u64) -> u64
             requires x < 4 && x < 4
         {
             (x)
         }
         machine empty_choice() -> Choice {
             (Choice::Empty)
         }
         machine entry(c: @Catalog) -> u64 terminates? {
             let _empty: Choice = empty_choice();
             let _bounded: u64 = dup_bound(1);
             transition { _ -> each(c, 0, 0) }
             machine each(c: @Catalog, pos: u64, acc: u64) -> u64
                 terminates?
                 requires acc <= pos
             {
                 transition pos < c.count && pos < 4 {
                     true -> consider(c, pos, acc),
                     false -> (acc)
                 }
             }
             machine consider(c: @Catalog, pos: u64, acc: u64) -> u64
                 terminates?
                 requires pos < 4 && pos < c.count && acc <= pos
             {
                 let item: @Item = get_item(c, pos);
                 let ok: bool = check_id(get_id(item));
                 transition ok {
                     true -> each(c, pos + 1, acc + 1),
                     _ -> each(c, pos + 1, acc)
                 }
             }
         }",
    );
    // Every lowered proposition must satisfy canonical wire validation
    // (e.g., duplicate `pos < 4 && pos < 4` must not emit a 1-element Conjunction).
    for machine in &elaboration.module.machines {
        for clause in machine
            .contract
            .requires
            .iter()
            .chain(&machine.contract.source_checked_requires)
        {
            clause
                .validate()
                .expect("lowered contract clause must be canonically valid");
        }
    }
    assert!(matches!(
        crate::judge(Ok(elaboration)).unwrap(),
        crate::RouteVerdict::Accepted(_)
    ));
}

fn judge_with_byte_observation(source: &str) -> crate::RouteVerdict {
    use std::sync::Arc;
    let core_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library/core");
    let full = format!("use {{omega}}/language/core/collections/byte_observation.omg;\n{source}");
    let mut sources = crate::source_inputs::SourceMap::default();
    let user = sources
        .add_checked_instance(
            "observation/source.omg".into(),
            full.as_str(),
            "observation".into(),
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([0x73; 32]).unwrap()),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let byte_obs_text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/collections/byte_observation.omg"
    ));
    let byte_obs = sources
        .add_checked_instance(
            core_root.join("collections/byte_observation.omg"),
            byte_obs_text,
            core_root.clone(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let indexing_text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/collections/indexing.omg"
    ));
    let indexing = sources
        .add_checked_instance(
            core_root.join("collections/indexing.omg"),
            indexing_text,
            core_root.clone(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(&full)
        .tokenize()
        .unwrap();
    let mut syntax = crate::frontend_fixture::parse_syntax_trees_with_id(user, &tokens).unwrap();
    for (id, text) in [(byte_obs, byte_obs_text), (indexing, indexing_text)] {
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        crate::frontend_fixture::parse(&mut syntax, id, &tokens).unwrap();
    }
    let bindings = crate::resolution::test_support::fixture_local_and_core_imports(
        &syntax, &sources, &core_root,
    );
    let resolved =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources)),
            top_level_bindings: bindings,
            retained_base: None,
        })
        .expect("resolve byte observation fixture");
    let typed = crate::typing::lower_symbol_resolved_trees(&resolved)
        .expect("type byte observation fixture");
    let typed = crate::prepare_fixture(typed);
    let root = typed
        .trees()
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "entry")
        .unwrap()
        .symbol;
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[root],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("lower byte observation fixture")
    .program;
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
    else {
        panic!("prepare byte observation fixture");
    };
    crate::judge(prepared.closure).expect("judge byte observation fixture")
}

#[test]
fn borrowed_sum_cases_are_judged_at_completion_and_in_callers() {
    let valid = "
        data State [copy] {
            case Pending;
            case Ready(value: u64);
        }
        machine prepare(s: @mutable State)
            ensures s in State::Ready
        {
            $s = State::Ready { value: 7 };
        }
        machine init(s: @write State)
            ensures s in State::Ready
        {
            $s = State::Ready { value: 9 };
        }
        machine keep_ready(s: @State) -> u64
            requires s in State::Ready
            ensures s in State::Ready
        {
            transition s {
                State::Ready { value } -> value,
                _ -> 0
            }
        }
        machine entry() -> u64 {
            mutable a: State = State::Pending;
            prepare(@mutable a);
            let x: u64 = keep_ready(@a);
            mutable b: State = State::Pending;
            init(@write b);
            let _y: u64 = keep_ready(@b);
            x
        }
    ";
    let verdict = crate::judge(Ok(storage_fixture(valid))).unwrap();
    assert!(
        matches!(verdict, crate::RouteVerdict::Accepted(_)),
        "borrowed sum completion cases should be accepted in both callee and caller: {verdict:?}"
    );

    let wrong_mutable = valid.replace("$s = State::Ready { value: 7 };", "$s = State::Pending;");
    assert!(
        matches!(
            crate::judge(Ok(storage_fixture(&wrong_mutable))).unwrap(),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "mutable sum writing the wrong case must fail with an unproved guarantee"
    );

    let wrong_write_only = valid.replace("$s = State::Ready { value: 9 };", "$s = State::Pending;");
    assert!(
        matches!(
            crate::judge(Ok(storage_fixture(&wrong_write_only))).unwrap(),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "write-only sum writing the wrong case must fail with an unproved guarantee"
    );

    let unproved_shared = "
        data State [copy] {
            case Pending;
            case Ready(value: u64);
        }
        machine entry(s: @State) -> u64
            ensures s in State::Ready
        {
            0
        }
    ";
    assert!(
        matches!(
            crate::judge(Ok(storage_fixture(unproved_shared))).unwrap(),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "shared sum without a proving requires must fail with an unproved guarantee"
    );
}

#[test]
fn write_only_indexed_reads_are_judged_at_completion() {
    let valid = "
        machine fill(out: @write [u64; 2])
            ensures out[0] == 42
        {
            out[0] = 42;
            out[1] = 7;
        }
        machine need_42(x: u64) -> u64
            requires x == 42
        {
            x
        }
        machine entry() -> u64 {
            mutable arr: [u64; 2] = [0, 0];
            fill(@write arr);
            need_42(arr[0])
        }
    ";
    assert!(
        matches!(
            crate::judge(Ok(storage_fixture(valid))).unwrap(),
            crate::RouteVerdict::Accepted(_)
        ),
        "write-only array completion read should be proved and learned by caller"
    );

    let wrong = valid.replace("out[0] = 42;", "out[0] = 99;");
    assert!(
        matches!(
            crate::judge(Ok(storage_fixture(&wrong))).unwrap(),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "write-only array writing the wrong element must fail with an unproved guarantee"
    );
}

#[test]
fn byte_predicates_on_non_shared_inputs_are_judged_at_completion() {
    let valid = r#"
        data Wrap<'a> {
            text: @'a [u8];
            count: u64;
        }
        machine set_literal(w: @mutable Wrap)
            ensures |byte_observation|::ascii_only(w.text)
        {
            w.text = "hello";
        }
        machine set_from_input<'a>(w: @mutable Wrap<'a>, src: @'a [u8])
            requires |byte_observation|::ascii_only(src)
            ensures |byte_observation|::ascii_only(w.text)
        {
            w.text = src;
        }
        machine preserve_field(w: @mutable Wrap)
            requires |byte_observation|::ascii_only(w.text)
            ensures |byte_observation|::ascii_only(w.text)
        {
            w.count = 1;
        }
        machine init_wrap(w: @write Wrap)
            ensures |byte_observation|::ascii_only(w.text)
        {
            $w = Wrap { text: "ok", count: 0 };
        }
        machine owned_wrap(w: Wrap) -> u64
            requires |byte_observation|::ascii_only(w.text)
            ensures |byte_observation|::ascii_only(w.text)
        {
            w.count
        }
        machine check_mutable_view(buf: @mutable [u8]) -> bool
            ensures !result || |byte_observation|::ascii_only(@buf)
        {
            let saved: bool = |byte_observation|::ascii_only(buf);
            transition saved {
                true -> true,
                false -> false
            }
        }
        machine entry() -> u64 {
            mutable w: Wrap = Wrap { text: "seed", count: 0 };
            set_literal(@mutable w);
            set_from_input(@mutable w, "abc");
            mutable kept: Wrap = Wrap { text: "ascii", count: 0 };
            preserve_field(@mutable kept);
            mutable out: Wrap = Wrap { text: "seed", count: 0 };
            init_wrap(@write out);
            mutable raw: [u8; 2] = [65u8, 66u8];
            let view: @mutable [u8] = @mutable raw[0..2];
            let _checked: bool = check_mutable_view(view);
            owned_wrap(Wrap { text: "hi", count: 3 })
        }
    "#;
    assert!(
        matches!(
            judge_with_byte_observation(valid),
            crate::RouteVerdict::Accepted(_)
        ),
        "valid completion byte predicates should be accepted: {:?}",
        judge_with_byte_observation(valid)
    );

    let bad_literal = valid.replace(r#"w.text = "hello";"#, r#"w.text = "he\xffo";"#);
    assert!(
        matches!(
            judge_with_byte_observation(&bad_literal),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "non-ASCII literal written to mutable record field must fail with an unproved guarantee"
    );

    let overwritten_field = valid.replace("w.count = 1;", r#"w.text = "he\xffo";"#);
    assert!(
        matches!(
            judge_with_byte_observation(&overwritten_field),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "overwriting a byte view field with non-ASCII must fail with an unproved guarantee"
    );

    let mutated_after_check = r#"
        machine entry(buf: @mutable [u8]) -> bool
            requires buf.length > 0
            ensures !result || |byte_observation|::ascii_only(@buf)
        {
            let saved: bool = |byte_observation|::ascii_only(buf);
            buf[0] = 255u8;
            transition saved {
                true -> true,
                false -> false
            }
        }
    "#;
    assert!(
        matches!(
            judge_with_byte_observation(mutated_after_check),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "mutating a byte view after checking its predicate must retire the saved predicate"
    );

    let unchecked_mutable = r#"
        machine entry(buf: @mutable [u8]) -> bool
            ensures !result || |byte_observation|::ascii_only(@buf)
        {
            true
        }
    "#;
    assert!(
        matches!(
            judge_with_byte_observation(unchecked_mutable),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "unchecked mutable byte view completion predicate must reject as unproved, not unsupported"
    );
}

fn judge_with_float_ops(source: &str) -> crate::RouteVerdict {
    use std::sync::Arc;
    let core_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library/core");
    let full = format!("use {{omega}}/language/core/float/float_operations.omg;\n{source}");
    let mut sources = crate::source_inputs::SourceMap::default();
    let user = sources
        .add_checked_instance(
            "observation/float_source.omg".into(),
            full.as_str(),
            "observation".into(),
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([0x74; 32]).unwrap()),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(&full)
        .tokenize()
        .unwrap();
    let mut syntax = crate::frontend_fixture::parse_syntax_trees_with_id(user, &tokens).unwrap();
    for rel in [
        "proof/foundation.omg",
        "proof/relation.omg",
        "proof/algebra.omg",
        "math/nat.omg",
        "math/nat_metric.omg",
        "math/int.omg",
        "math/rat.omg",
        "float/float_format.omg",
        "float/float_meaning.omg",
        "numeric/integer.omg",
        "numeric/numeric_policy.omg",
        "float/float_operations.omg",
    ] {
        let path = core_root.join(rel);
        let text = std::fs::read_to_string(&path).expect("read core file");
        let id = sources
            .add_checked_instance(
                path,
                text.as_str(),
                core_root.clone(),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(&text)
            .tokenize()
            .unwrap();
        crate::frontend_fixture::parse(&mut syntax, id, &tokens).unwrap();
    }
    let bindings = crate::resolution::test_support::fixture_local_and_core_imports(
        &syntax, &sources, &core_root,
    );
    let resolved =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources)),
            top_level_bindings: bindings,
            retained_base: None,
        })
        .expect("resolve float observation fixture");
    let typed = crate::typing::lower_symbol_resolved_trees(&resolved)
        .expect("type float observation fixture");
    let typed = crate::prepare_fixture(typed);
    let root = typed
        .trees()
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "entry")
        .unwrap()
        .symbol;
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[root],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("lower float observation fixture")
    .program;
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
    else {
        panic!("prepare float observation fixture");
    };
    crate::judge(prepared.closure).expect("judge float observation fixture")
}

#[test]
fn float_field_invariants_are_judged_on_records_and_joins() {
    let record_valid = "
        data PositiveReading [copy] requires value > 0.0 {
            value: f64;
        }

        machine need_positive(x: f64) -> f64
            requires x > 0.0
        {
            x
        }

        machine inspect(r: @PositiveReading) -> f64 {
            need_positive(r.value)
        }

        machine entry() -> f64 {
            mutable r: PositiveReading = PositiveReading { value: 2.5 };
            r.value = 3.5;
            inspect(@r)
        }
    ";
    let verdict = judge_with_float_ops(record_valid);
    assert!(
        matches!(verdict, crate::RouteVerdict::Accepted(_)),
        "record with f64 standing invariant should be accepted: {verdict:?}"
    );

    let bad_init = record_valid.replace("value: 2.5", "value: -1.0");
    assert!(
        matches!(
            judge_with_float_ops(&bad_init),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "negative f64 construction must fail the record invariant as unproved"
    );

    let bad_store = record_valid.replace("r.value = 3.5;", "r.value = -1.0;");
    assert!(
        matches!(
            judge_with_float_ops(&bad_store),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "negative f64 field store must fail the record invariant as unproved"
    );

    let join_valid = "
        data Threshold [copy] {
            limit: f64;
        }

        machine need_positive(x: f64) -> f64
            requires x > 0.0
        {
            x
        }

        machine entry(cfg: @Threshold) -> f64
            terminates?
            requires cfg.limit > 0.0
        {
            transition { _ -> step(cfg, 0) }
            machine step(cfg: @Threshold, i: u64) -> f64
                terminates?
                requires i <= 4 && cfg.limit > 0.0
            {
                transition i < 4 {
                    true -> step(cfg, i + 1),
                    false -> need_positive(cfg.limit)
                }
            }
        }
    ";
    let join_verdict = judge_with_float_ops(join_valid);
    assert!(
        matches!(join_verdict, crate::RouteVerdict::Accepted(_)),
        "join invariant naming an f64 field should be accepted: {join_verdict:?}"
    );

    let join_unproved = join_valid.replace("requires cfg.limit > 0.0", "");
    assert!(
        matches!(
            judge_with_float_ops(&join_unproved),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "omitting the f64 entry premise must reject the join invariant as unproved"
    );
}

#[test]
fn unread_owned_sum_entry_case_rejects_as_unproved() {
    let valid = "
        data State [copy] {
            case Pending;
            case Ready(value: u64);
        }
        machine entry(s: State) -> u64
            requires s in State::Ready
            ensures s in State::Ready
        {
            0
        }
    ";
    let verdict = crate::judge(Ok(storage_fixture(valid))).unwrap();
    assert!(
        matches!(verdict, crate::RouteVerdict::Accepted(_)),
        "owned sum entry case matching requires should be accepted: {verdict:?}"
    );

    let unproved = valid.replace("requires s in State::Ready", "");
    let rejected = crate::judge(Ok(storage_fixture(&unproved))).unwrap();
    assert!(
        matches!(
            rejected,
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "unread owned sum with unproved ensures case must reject as unproved, not unsupported: {rejected:?}"
    );
}

#[test]
fn retained_transparent_mutable_reference_keeps_exact_store_and_read_facts() {
    let valid = "
        data Choice [copy] {
            case Empty;
            case Full(value: u64);
        }
        machine clear(destination: @mutable Choice) {
            $destination = Choice::Empty;
        }
        machine capture<'a>(choice: @'a mutable Choice, other: @mutable Choice) -> @'a mutable Choice {
            clear(other);
            choice
        }
        machine retain<'a>(slot: @'a mutable u64) -> @'a mutable u64 {
            slot
        }
        machine restore(slot: @mutable u64, value: u64)
            ensures $slot == value
        {
            $slot = value;
        }
        machine need_42(value: u64) -> u64
            requires value == 42
        {
            value
        }
        machine entry(input: Choice) -> u64 {
            mutable choice: Choice = input;
            mutable other: Choice = Choice::Full { value: 7 };
            let saved: bool = capture(@mutable choice, @mutable other) in Choice::Full;
            clear(@mutable other);
            let _from_case: u64 = match saved {
                true -> choice.value,
                false -> 0
            };
            mutable slot: u64 = 0;
            let kept: @mutable u64 = retain(@mutable slot);
            restore(kept, 42);
            let _from_restore: u64 = need_42(slot);
            let kept2: @mutable u64 = retain(@mutable slot);
            $kept2 = 42;
            need_42(slot)
        }
    ";
    let verdict = crate::judge(Ok(storage_fixture(valid))).unwrap();
    assert!(
        matches!(verdict, crate::RouteVerdict::Accepted(_)),
        "transparent retained mutable reference must keep saved case, restore ensures, and direct store facts: {verdict:?}"
    );

    let overwritten_case = valid.replace("clear(@mutable other);", "clear(@mutable choice);");
    assert!(
        !matches!(
            crate::judge(Ok(storage_fixture(&overwritten_case))).unwrap(),
            crate::RouteVerdict::Accepted(_)
        ),
        "mutating choice after saving its case predicate must still reject payload access"
    );

    let wrong_restore = valid.replace("restore(kept, 42);", "restore(kept, 99);");
    assert!(
        matches!(
            crate::judge(Ok(storage_fixture(&wrong_restore))).unwrap(),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "restoring the wrong value through a retained reference must fail the downstream requirement"
    );

    let wrong_direct_store = valid.replace("$kept2 = 42;", "$kept2 = 99;");
    assert!(
        matches!(
            crate::judge(Ok(storage_fixture(&wrong_direct_store))).unwrap(),
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "storing the wrong value directly through a retained reference must fail the downstream requirement"
    );
}

#[test]
fn owned_cleanup_judges_shared_and_mutable_view_payloads() {
    // A `dropped by` value carrying a shared element view cannot mutate the
    // caller's backing array, so pre-drop element facts survive cleanup.
    let shared_view = r#"
        data SharedHolder<'a> dropped by release_shared {
            items: @'a [u64];
            flag: u32;
        }
        machine release_shared<'a>(holder: SharedHolder<'a>) {
            mutable copy: SharedHolder<'a> = holder;
            copy.flag = 1u32;
            let { items as _, flag as _ } = move copy;
        }
        machine require_ten(value: u64) -> u64 requires value == 10u64 { value }
        machine entry() -> u64 {
            let items: [u64; 2] = [10u64, 20u64];
            let _: u64 = scoped(@items);
            require_ten(items[0])
        }
        machine scoped(buf: @[u64; 2]) -> u64 {
            let holder: SharedHolder = SharedHolder { items: @buf[..], flag: 0u32 };
            holder.items[0]
        }
    "#;
    let verdict = crate::judge(Ok(storage_fixture(shared_view))).unwrap();
    assert!(
        matches!(verdict, crate::RouteVerdict::Accepted(_)),
        "shared view payload in dropped-by value must be accepted and preserve backing facts: {verdict:?}"
    );

    // A `dropped by` value carrying a mutable byte view can overwrite the
    // caller's backing array on cleanup: a fresh post-drop read compiles,
    // while relying on the stale pre-drop element value is rejected.
    let mutable_view_valid = r#"
        data MutableHolder<'a> dropped by release_mutable {
            bytes: @'a mutable [u8];
        }
        machine release_mutable<'a>(holder: MutableHolder<'a>) {
            let { bytes } = move holder;
            transition bytes.length > 0 {
                true -> write_first(bytes),
                false -> finish()
            }
            machine write_first(target: @mutable [u8]) requires target.length > 0 {
                target[0] = 99u8;
            }
            machine finish() {}
        }
        machine require_ten(value: u8) -> u8 requires value == 10u8 { value }
        machine entry() -> u8 {
            mutable bytes: [u8; 2] = [10u8, 20u8];
            let _: u8 = match true {
                true -> {
                    let _holder: MutableHolder = MutableHolder { bytes: @mutable bytes[..] };
                    0u8
                },
                false -> 0u8
            };
            bytes[0]
        }
    "#;
    let verdict = crate::judge(Ok(storage_fixture(mutable_view_valid))).unwrap();
    assert!(
        matches!(verdict, crate::RouteVerdict::Accepted(_)),
        "mutable view payload in dropped-by value must be judged instead of refused as unsupported: {verdict:?}"
    );

    // Negative twin: asserting the pre-drop value `bytes[0] == 10u8` after
    // `MutableHolder` runs `release_mutable` on the edge into `after` must be
    // rejected because cleanup records an overwrite on `bytes`.
    let mutable_view_stale = mutable_view_valid.replace("bytes[0]", "require_ten(bytes[0])");
    let stale_verdict = crate::judge(Ok(storage_fixture(&mutable_view_stale))).unwrap();
    assert!(
        matches!(
            stale_verdict,
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "mutable view cleanup must invalidate pre-drop backing facts on the cleanup edge: {stale_verdict:?}"
    );
}

#[test]
fn solved_initialization_reuses_nested_joins_and_rejects_uninitialized_and_mutated_twins() {
    let valid = r#"
        data Pair [copy] {
            a: u64;
            b: u64;
            c: u64;
        }
        machine entry(input: Pair, flag1: bool, flag2: bool, flag3: bool) -> Pair {
            let joined: Pair = match flag1 {
                true -> Pair { a: input.a, b: input.b, c: 1u64 },
                false -> match flag2 {
                    true -> Pair { a: input.a, b: 2u64, c: input.c },
                    false -> match flag3 {
                        true -> Pair { a: 3u64, b: input.b, c: input.c },
                        false -> input
                    }
                }
            };
            Pair {
                a: joined.a,
                b: joined.b,
                c: joined.c
            }
        }
    "#;
    let verdict = crate::judge(Ok(storage_fixture(valid))).unwrap();
    assert!(
        matches!(verdict, crate::RouteVerdict::Accepted(_)),
        "nested structural join with unwritten input parameter must pass: {verdict:?}"
    );

    // Negative twin 1: vacating a moved-out non-copy record on one branch of a
    // nested join must still be refused as Unestablished when the join reads it.
    let uninitialized_arm = r#"
        data Boxed {
            a: u64;
            b: u64;
        }
        machine consume(value: Boxed) -> u64 {
            value.a
        }
        machine entry(flag1: bool, flag2: bool) -> u64 {
            let item: Boxed = Boxed { a: 1u64, b: 2u64 };
            let _: u64 = match flag1 {
                true -> 0u64,
                false -> match flag2 {
                    true -> consume(move item),
                    false -> 1u64
                }
            };
            item.b
        }
    "#;
    let bad_verdict = crate::judge(Ok(storage_fixture(uninitialized_arm))).unwrap();
    assert!(
        matches!(
            bad_verdict,
            crate::RouteVerdict::Rejected { ref unestablished, .. } if !unestablished.is_empty()
        ),
        "partially vacated storage across nested join must still refuse as Unestablished: {bad_verdict:?}"
    );

    // Negative twin 2: a mutable parameter whose field is overwritten must NOT
    // take the unwritten-parameter shortcut and assume its entry value survived.
    let mutated_param = r#"
        data Counter [copy] {
            value: u64;
        }
        machine require_ten(v: u64) -> u64 requires v == 10u64 { v }
        machine entry(c: @mutable Counter, flag: bool) -> u64 requires c.value == 10u64 {
            let _: u64 = match flag {
                true -> {
                    c.value = 20u64;
                    1u64
                },
                false -> 0u64
            };
            require_ten(c.value)
        }
    "#;
    let mutated_verdict = crate::judge(Ok(storage_fixture(mutated_param))).unwrap();
    assert!(
        matches!(
            mutated_verdict,
            crate::RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "mutated parameter field must not be treated as unchanged entry parameter: {mutated_verdict:?}"
    );
}
