use super::bindings::formal_observation_path;
use super::*;
use semantic_vocabulary::StructuralFieldId;

#[test]
fn call_observation_keeps_the_first_readable_formal_across_exact_prefixes() {
    let root = PlaceId::new(1).unwrap();
    let field = StructuralFieldId::new(2).unwrap();
    let sibling = StructuralFieldId::new(3).unwrap();
    let at = |root, segments| Lineage { root, segments };
    let whole = at(root, vec![]);
    let narrowed = at(root, vec![Segment::Field(field)]);
    let disjoint = at(root, vec![Segment::Field(sibling)]);
    let foreign = at(PlaceId::new(2).unwrap(), vec![]);
    let recorded = at(root, vec![Segment::Field(field), Segment::FixedIndex(4)]);

    let mut readable = [
        (&disjoint, 0),
        (&foreign, 1),
        (&whole, 4),
        (&narrowed, 3),
        (&narrowed, 2),
    ];
    readable.sort_unstable();
    assert_eq!(
        formal_observation_path(&readable, &recorded),
        Some((2, vec![CanonicalStructuralPathSegment::FixedIndex(4)]))
    );
    let readable = [(&whole, 1), (&narrowed, 2)];
    assert_eq!(
        formal_observation_path(&readable, &recorded),
        Some((
            1,
            vec![
                CanonicalStructuralPathSegment::Field(field),
                CanonicalStructuralPathSegment::FixedIndex(4)
            ]
        ))
    );
    assert_eq!(
        formal_observation_path(&[(&disjoint, 0), (&foreign, 1)], &recorded),
        None
    );
}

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
    trace.crossed_entries[index(owner.get())] = true;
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
                    let crossed = vec![false; graph.block_count()];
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
fn a_runtime_index_can_name_an_actual_but_cannot_enter_a_formal_path() {
    let root = PlaceId::new(1).unwrap();
    let selector = ValueId::new(1).unwrap();
    let whole = Lineage {
        root,
        segments: Vec::new(),
    };
    let actual = Lineage {
        root,
        segments: vec![Segment::RuntimeIndex { selector }],
    };
    let mut recorded = actual.clone();
    recorded.segments.push(Segment::FixedIndex(4));

    assert_eq!(formal_observation_path(&[(&whole, 0)], &recorded), None);
    assert_eq!(
        formal_observation_path(&[(&whole, 0), (&actual, 1)], &recorded),
        Some((1, vec![CanonicalStructuralPathSegment::FixedIndex(4)]))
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
