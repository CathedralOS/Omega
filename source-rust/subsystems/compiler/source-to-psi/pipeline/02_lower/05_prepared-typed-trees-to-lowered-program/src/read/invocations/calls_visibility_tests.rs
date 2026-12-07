//! A retained private boundary schema grants no source-call visibility.

use crate::read::Program;
use crate::source_inputs::SourceMap;
use crate::source_state::TypedTrees;
use crate::source_state::machine::{Machine, MachineBodyStatus};
use crate::source_state::name::Identifier;
use crate::source_state::signature::{AuthoredServiceReachRow, StateSignature};
use crate::source_state::state::State;
use crate::source_state::trait_definition::TraitDefinition;
use crate::source_state::types::TypeReferenceNode;
use crate::source_symbols::SymbolTableBuilder;
use semantic_vocabulary::PackageKeyIdentity;
use source_admission::SourceOrigin;
use source_provenance::DependencyScope;
use source_text::{SourceSpan, Span};
use std::sync::Arc;
use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

struct Fixture {
    typed: TypedTrees,
    app: SymbolHandle,
    helper: SymbolHandle,
    callback_binder: SymbolHandle,
    owner: SymbolHandle,
    requirement: SymbolHandle,
    /// A second state under `helper`, which no source name can denote.
    inner_state: SymbolHandle,
}

impl Fixture {
    fn static_callback(
        &mut self,
        forwarded: bool,
        final_selection: Option<crate::source_state::AuthoredDeclarationSelectionOccurrenceId>,
    ) -> (SymbolHandle, SymbolHandle) {
        use crate::source_state::data::{
            MachineParameterContract, TypeParameter, TypeParameterKind,
        };
        use crate::source_state::expression::StaticMachineArgument;
        use crate::source_state::static_applications::{
            StaticMachineBinding, StaticMachineBindingValue,
        };
        let binder = self.callback_binder;
        let unit = self
            .typed
            .machine_states(self.typed.machine_by_symbol(self.app).unwrap())[0]
            .return_type;
        let parameters = self.typed.data_type_parameters.insert_many([TypeParameter {
            symbol: binder,
            name: Identifier::from("Visit"),
            kind: TypeParameterKind::Machine {
                contract: MachineParameterContract::Structural(Box::new(StateSignature {
                    symbol: binder,
                    return_type: unit,
                    ..Default::default()
                })),
            },
            ..Default::default()
        }]);
        self.typed.machine_mut(1).type_parameters = parameters;
        let occurrence = self
            .typed
            .record_resolved_authored_declaration_selection_once(
                self.typed.symbols.symbol_source_span(self.app).unwrap(),
                crate::source_state::AuthoredDeclarationSelectionExposure::PrivateImplementation,
                crate::source_state::AuthoredDeclarationSelectionKind::StaticArgument,
                self.app,
            )
            .unwrap();
        let template_state = self
            .typed
            .machine_states(self.typed.machine_by_symbol(self.helper).unwrap())[0]
            .clone();
        let mut supplier = self.app;
        let selections = forwarded
            .then_some(occurrence)
            .into_iter()
            .chain([final_selection.unwrap_or(occurrence)]);
        for selection in selections {
            let argument = StaticMachineArgument {
                symbol: self.app,
                authored_selection: Some(selection),
                ..Default::default()
            };
            let instance = self.typed.symbols.insert_generated_root_from(
                self.helper,
                SymbolKind::Machine,
                "selected",
            );
            let state = self
                .typed
                .symbols
                .insert_generated_children_from(
                    instance,
                    [(template_state.symbol, SymbolKind::State, "run")],
                )
                .start();
            let application = self
                .typed
                .expression_table
                .retain_static_machine_application(
                    self.helper,
                    Identifier::from("helper"),
                    std::slice::from_ref(&argument),
                );
            let source = self
                .typed
                .expression_table
                .static_machine_application_mut(application);
            source.lexical_owner = supplier;
            source.binding_declaration = self.helper;
            self.typed
                .expression_table
                .set_static_machine_application_bindings(
                    application,
                    &[StaticMachineBinding {
                        parameter: binder,
                        value: StaticMachineBindingValue::Machine(argument),
                    }],
                );
            self.typed
                .prepare_static_callback_requirements(application)
                .unwrap();
            let states = self.typed.machine_states.insert_many([State {
                symbol: state,
                ..template_state.clone()
            }]);
            self.typed.push_machine(Machine {
                symbol: instance,
                states,
                body_is_present: true,
                body_status: MachineBodyStatus::Complete,
                ..Default::default()
            });
            let correspondence = self.typed.captured_machine_states.insert_many([
                crate::source_state::CapturedMachineState {
                    template: template_state.symbol,
                    instance: state,
                },
            ]);
            self.typed
                .machine_specializations
                .push(crate::source_state::MachineSpecialization {
                    template: self.helper,
                    instance,
                    template_parameters: parameters,
                    binding_application: application,
                    states: correspondence,
                    ..Default::default()
                });
            supplier = instance;
        }
        (supplier, binder)
    }
    fn new(declares_no_crash_route: bool) -> Self {
        Self::with_effects(declares_no_crash_route, false, false)
    }

    fn with_effects(declares_no_crash_route: bool, suspends: bool, blocks: bool) -> Self {
        Self::with_scope_and_effects(
            declares_no_crash_route,
            suspends,
            blocks,
            DependencyScope::Product,
        )
    }

    fn with_scope_and_effects(
        declares_no_crash_route: bool,
        suspends: bool,
        blocks: bool,
        scope: DependencyScope,
    ) -> Self {
        Self::with_owner_provenance(declares_no_crash_route, suspends, blocks, scope, true)
    }

    fn with_owner_provenance(
        declares_no_crash_route: bool,
        suspends: bool,
        blocks: bool,
        scope: DependencyScope,
        retain_provenance: bool,
    ) -> Self {
        let app_text = "machine entry() { Raw::read(); }";
        let supplier_text = format!(
            "boundary trait Raw {{ machine read() reaches none {} {} {}; }}\n\
             machine helper() {{ Raw::read(); }}",
            if declares_no_crash_route {
                "crashes none"
            } else {
                ""
            },
            if suspends { "suspends" } else { "" },
            if blocks { "blocks" } else { "" },
        );
        let mut sources = SourceMap::default();
        let ids = [
            (1, "app/main.omg", "app", app_text),
            (2, "dep/raw.omg", "dep", &supplier_text),
        ]
        .into_iter()
        .map(|(package, path, root, text)| {
            sources
                .add_checked_instance(
                    path.into(),
                    text,
                    root.into(),
                    Some(PackageKeyIdentity::from_digest([package; 32]).unwrap()),
                    SourceOrigin::User,
                    source_admission::SourceResolutionStratum::Base,
                    scope,
                )
                .source_id
        })
        .collect::<Vec<_>>();
        let span = |source, text: &str, name: &str| {
            let start = text.find(name).unwrap();
            SourceSpan::new(source, Span::new(start, start + name.len()))
        };
        let mut symbols = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (
                    SymbolKind::Machine,
                    SymbolNameRef::Source(span(ids[0], app_text, "entry")),
                ),
                (
                    SymbolKind::Machine,
                    SymbolNameRef::Source(span(ids[1], &supplier_text, "helper")),
                ),
                (
                    SymbolKind::Trait,
                    if retain_provenance {
                        SymbolNameRef::Source(span(ids[1], &supplier_text, "Raw"))
                    } else {
                        SymbolNameRef::Static("Raw")
                    },
                ),
            ],
        );
        let [app, helper, owner] = [0, 1, 2].map(|index| declarations.handle_at(index));
        let requirement = symbols
            .insert_children(
                owner,
                [(
                    SymbolKind::State,
                    SymbolNameRef::Source(span(ids[1], &supplier_text, "read")),
                )],
            )
            .start();
        let mut callback_binder = SymbolHandle::invalid();
        let mut inner_state = SymbolHandle::invalid();
        let states = [app, helper].map(|machine| {
            let mut children = vec![(SymbolKind::State, SymbolNameRef::Static("run"))];
            if machine == helper {
                children.push((SymbolKind::MachineParameter, SymbolNameRef::Static("Visit")));
                children.push((SymbolKind::State, SymbolNameRef::Static("inner")));
            }
            let children = symbols.insert_children(machine, children);
            if machine == helper {
                callback_binder = children.handle_at(1);
                inner_state = children.handle_at(2);
            }
            children.start()
        });
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let unit = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        for ((symbol, state), name) in [app, helper]
            .into_iter()
            .zip(states)
            .zip(["entry", "helper"])
        {
            let states = typed.machine_states.insert_many([State {
                symbol: state,
                return_type: unit,
                ..Default::default()
            }]);
            typed.push_machine(Machine {
                symbol,
                name: Identifier::generated(name),
                states,
                body_is_present: true,
                body_status: MachineBodyStatus::Complete,
                ..Default::default()
            });
        }
        // The hand-built signature records the source's explicit reaches none.
        let no_services = typed.service_reach_rows.intern(Vec::new());
        let machines = typed.trait_machine_signatures.insert_many([StateSignature {
            service_reach_row: no_services,
            symbol: requirement,
            name: Identifier::generated("read"),
            return_type: unit,
            contract_axes: language_core::CallableContractAxes::from_clauses(
                true,
                declares_no_crash_route,
                false,
            )
            .unwrap(),
            suspends,
            blocks,
            ..Default::default()
        }]);
        typed.service_reaches.intern(owner, "Raw");
        typed.push_trait_definition(TraitDefinition {
            symbol: owner,
            name: Identifier::generated("Raw"),
            is_boundary: true,
            machines,
            ..Default::default()
        });
        typed
            .authored_service_reach_rows
            .push(AuthoredServiceReachRow {
                owner: requirement,
                keyword_source_spans: Vec::new(),
                targets: Vec::new(),
                installation_bound: false,
            });
        Self {
            typed,
            app,
            helper,
            callback_binder,
            owner,
            requirement,
            inner_state,
        }
    }

    fn call_source(&self, caller: SymbolHandle) -> crate::SourceOrigin {
        crate::SourceOrigin::of(self.typed.symbols.symbol_source_span(caller).unwrap())
    }
}

#[test]
fn forwarded_private_callbacks_keep_the_original_selection_visibility() {
    for forwarded in [false, true] {
        let mut fixture = Fixture::new(true);
        let (instance, binder) = fixture.static_callback(forwarded, None);
        let mut program = Program::new(&fixture.typed, false);
        let caller = program.machine(instance).unwrap();
        let (authored, selected) = program
            .static_machine_target(caller, fixture.app, binder)
            .unwrap();
        assert_eq!(authored, binder);
        let retargeted = program
            .call_selected(
                caller,
                &[],
                fixture.helper,
                &[],
                fixture.call_source(fixture.helper),
                None,
                selected,
            )
            .unwrap_err();
        assert_eq!(
            retargeted.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        assert_eq!(retargeted.detail, "static call changed its selected target");
        let call = program
            .call_selected(
                caller,
                &[],
                fixture.app,
                &[],
                fixture.call_source(fixture.app),
                None,
                selected,
            )
            .unwrap();
        program.retain_static_reach(caller, call, selected).unwrap();
        let refused = program
            .call(
                caller,
                &[],
                fixture.app,
                &[],
                fixture.call_source(fixture.app),
                None,
            )
            .unwrap_err();
        assert_eq!(
            refused.detail,
            "cannot call a private machine of another package"
        );
        assert!(
            program
                .static_machine_target(caller, fixture.helper, binder)
                .is_err(),
            "a binder cannot redirect its target"
        );
        assert!(
            program
                .static_machine_target(caller, fixture.app, fixture.helper)
                .is_err(),
            "an unrelated declaration is not a callback binder"
        );
    }
}

#[test]
fn a_callback_receipt_cannot_retarget_its_authored_selection() {
    use crate::source_state::{
        AuthoredDeclarationSelectionExposure as Exposure, AuthoredDeclarationSelectionKind as Kind,
    };
    for (kind, exposure, wrong_target) in [
        (Kind::Call, Exposure::PrivateImplementation, false),
        (Kind::StaticArgument, Exposure::PublicInterface, false),
        (Kind::StaticArgument, Exposure::PrivateImplementation, true),
    ] {
        let mut fixture = Fixture::new(true);
        let occurrence = fixture
            .typed
            .record_resolved_authored_declaration_selection_once(
                fixture
                    .typed
                    .symbols
                    .symbol_source_span(fixture.app)
                    .unwrap(),
                exposure,
                kind,
                if wrong_target {
                    fixture.helper
                } else {
                    fixture.app
                },
            )
            .unwrap();
        let (instance, _) = fixture.static_callback(true, Some(occurrence));
        let mut program = Program::new(&fixture.typed, false);
        let refused = program.machine(instance).unwrap_err();
        if exposure == Exposure::PublicInterface {
            assert_eq!(
                refused.detail,
                "a public interface cannot select a private machine"
            );
        } else {
            assert_eq!(
                refused.reason,
                terminal_check_tables::RefusalReason::ForeignIdentity
            );
            assert_eq!(
                refused.detail,
                "static call argument changed its authored selection"
            );
        }
    }
}

#[test]
fn a_callback_selection_in_another_package_does_not_grant_private_visibility() {
    let mut fixture = Fixture::new(true);
    let occurrence = fixture
        .typed
        .record_resolved_authored_declaration_selection_once(
            fixture
                .typed
                .symbols
                .symbol_source_span(fixture.helper)
                .unwrap(),
            crate::source_state::AuthoredDeclarationSelectionExposure::PrivateImplementation,
            crate::source_state::AuthoredDeclarationSelectionKind::StaticArgument,
            fixture.app,
        )
        .unwrap();
    let (instance, _) = fixture.static_callback(true, Some(occurrence));
    let mut program = Program::new(&fixture.typed, false);
    let refused = program.machine(instance).unwrap_err();
    assert_eq!(
        refused.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        refused.source_span,
        fixture.typed.symbols.symbol_source_span(fixture.helper)
    );
    assert_eq!(
        refused.detail,
        "cannot call a private machine of another package"
    );
}

#[test]
fn a_public_interface_can_select_a_public_callback() {
    let mut fixture = Fixture::new(true);
    fixture.typed.machine_mut(0).is_public = true;
    let occurrence = fixture
        .typed
        .record_resolved_authored_declaration_selection_once(
            fixture
                .typed
                .symbols
                .symbol_source_span(fixture.app)
                .unwrap(),
            crate::source_state::AuthoredDeclarationSelectionExposure::PublicInterface,
            crate::source_state::AuthoredDeclarationSelectionKind::StaticArgument,
            fixture.app,
        )
        .unwrap();
    let (instance, binder) = fixture.static_callback(true, Some(occurrence));
    let mut program = Program::new(&fixture.typed, false);
    let caller = program.machine(instance).unwrap();
    let (_, selected) = program
        .static_machine_target(caller, fixture.app, binder)
        .unwrap();
    program
        .call_selected(
            caller,
            &[],
            fixture.app,
            &[],
            fixture.call_source(fixture.app),
            None,
            selected,
        )
        .unwrap();
}

#[test]
fn reusing_a_specialization_checks_each_callers_static_selection() {
    use crate::source_state::expression::StaticMachineArgument;
    let mut fixture = Fixture::new(true);
    let (instance, _) = fixture.static_callback(false, None);
    let original = fixture
        .typed
        .machine_specialization(instance)
        .unwrap()
        .binding_application;
    let mut argument = fixture
        .typed
        .expression_table
        .static_machine_application_arguments(original)[0]
        .clone();
    let foreign = fixture
        .typed
        .record_resolved_authored_declaration_selection_once(
            fixture
                .typed
                .symbols
                .symbol_source_span(fixture.helper)
                .unwrap(),
            crate::source_state::AuthoredDeclarationSelectionExposure::PrivateImplementation,
            crate::source_state::AuthoredDeclarationSelectionKind::StaticArgument,
            fixture.app,
        )
        .unwrap();
    argument.authored_selection = Some(foreign);
    let forged = fixture
        .typed
        .expression_table
        .retain_static_machine_application(fixture.helper, Identifier::from("helper"), &[argument]);
    let missing = fixture
        .typed
        .expression_table
        .retain_static_machine_application(
            fixture.helper,
            Identifier::from("helper"),
            &[StaticMachineArgument {
                symbol: fixture.app,
                ..Default::default()
            }],
        );
    let mut program = Program::new(&fixture.typed, false);
    let caller = program.machine(fixture.app).unwrap();
    program
        .applies_nothing(caller, instance, original, &[])
        .unwrap();
    let refused = program
        .applies_nothing(caller, instance, forged, &[])
        .unwrap_err();
    assert_eq!(
        refused.detail,
        "cannot call a private machine of another package"
    );
    assert!(
        program
            .applies_nothing(caller, instance, missing, &[])
            .is_err()
    );
}

#[test]
fn selecting_a_private_native_schema_does_not_require_app_call_visibility() {
    let fixture = Fixture::new(true);
    let mut program = Program::new(&fixture.typed, false);
    let app = program.machine(fixture.app).unwrap();
    program
        .selected_declarations(app, &[fixture.owner, fixture.requirement])
        .unwrap();
    assert_eq!(program.boundaries.rows.len(), 1);
}

#[test]
fn a_generic_body_keeps_boundary_routing_and_private_visibility() {
    use crate::body::{CallTarget, ExpressionKind};
    use crate::source_state::statement::TableCall;

    let fixture = Fixture::new(true);
    for caller in [fixture.helper, fixture.app] {
        let mut program = Program::new(&fixture.typed, true);
        let machine = program.machine(caller).unwrap();
        let source = fixture.call_source(caller);
        let call = TableCall {
            target_symbol: fixture.requirement,
            source_span: fixture.typed.symbols.symbol_source_span(caller).unwrap(),
            ..Default::default()
        };
        let read = program.call_statement(machine, &[], &call, source);
        if caller == fixture.helper {
            let read = read.expect("a generic caller can use its own package's boundary");
            assert!(matches!(
                read.kind,
                ExpressionKind::Call {
                    callee: CallTarget::Boundary { .. },
                    ..
                }
            ));
            assert_eq!(program.boundaries.rows.len(), 1);
        } else {
            assert_eq!(
                read.unwrap_err().detail,
                "cannot call a private machine of another package"
            );
        }
    }
}

#[test]
fn a_private_boundary_call_is_allowed_inside_its_package() {
    let fixture = Fixture::new(true);
    let mut program = Program::new(&fixture.typed, false);
    let helper = program.machine(fixture.helper).unwrap();
    program
        .call(
            helper,
            &[],
            fixture.requirement,
            &[],
            fixture.call_source(fixture.helper),
            None,
        )
        .unwrap();
}

#[test]
fn a_selected_private_boundary_still_refuses_another_packages_call() {
    let fixture = Fixture::new(true);
    let mut program = Program::new(&fixture.typed, false);
    let app = program.machine(fixture.app).unwrap();
    let helper = program.machine(fixture.helper).unwrap();
    program
        .call(
            helper,
            &[],
            fixture.requirement,
            &[],
            fixture.call_source(fixture.helper),
            None,
        )
        .unwrap();
    program
        .selected_declarations(app, &[fixture.owner, fixture.requirement])
        .unwrap();
    assert_eq!(program.boundaries.rows.len(), 1);
    let refused = program
        .call(
            app,
            &[],
            fixture.requirement,
            &[],
            fixture.call_source(fixture.app),
            None,
        )
        .unwrap_err();
    assert_eq!(
        refused.detail,
        "cannot call a private machine of another package"
    );
}

#[test]
fn selected_native_schemas_still_require_their_complete_contract() {
    let fixture = Fixture::new(false);
    let mut program = Program::new(&fixture.typed, false);
    let app = program.machine(fixture.app).unwrap();
    let refused = program
        .selected_declarations(app, &[fixture.owner, fixture.requirement])
        .unwrap_err();
    assert!(
        refused
            .detail
            .contains("boundary requirement has an open crash ceiling")
            && refused.detail.contains("crashes none"),
        "{}",
        refused.detail
    );
    assert!(program.boundaries.rows.is_empty());
}

#[test]
fn selected_native_declarations_preserve_each_operational_flag() {
    for (suspends, blocks) in [(true, false), (false, true)] {
        let fixture = Fixture::with_effects(true, suspends, blocks);
        // Selecting a declaration does not invoke it. Read the declaration
        // module through ordinary elaboration and its publication metadata.
        let elaboration = crate::elaborate(
            &fixture.typed,
            crate::Compilation {
                calling: None,
                providers: None,
                entries: &[],
                subjects: &[],
                purpose: DependencyScope::Product,
                selected: &[fixture.owner, fixture.requirement],
                declaration_metadata: &[],
                bindings: &[],
                supplies: &[],
            },
        )
        .expect("the selected boundary retains its declared operational contract");
        assert_eq!(elaboration.module.interfaces.boundary_machines.len(), 1);
        let published = &elaboration.module.interfaces.boundary_machines[0]
            .declaration
            .as_ref()
            .expect("ordinary publication retains the checked boundary declaration")
            .source;
        assert_eq!(
            (
                published.published_may_suspend,
                published.published_may_block
            ),
            (suspends, blocks)
        );
    }
}

#[test]
fn a_requirement_signature_retains_operational_promises_without_an_executable_body() {
    for (suspends, blocks) in [(true, false), (false, true)] {
        let fixture = Fixture::with_effects(true, suspends, blocks);
        let (_, requirement) = fixture
            .typed
            .trait_machine_signature(fixture.requirement)
            .unwrap();
        let mut program = Program::new(&fixture.typed, false);
        let (identity, _) = program
            .witnessed(
                fixture.owner,
                fixture.requirement,
                &[],
                fixture.helper,
                None,
            )
            .expect("retain the signature for ordinary operational checking");
        assert_eq!(program.symbols.get(identity), Some(&requirement.symbol));
        let signature = program.signatures.get(identity).unwrap();
        assert_eq!(signature.operational.suspension, Some(suspends));
        assert_eq!(signature.operational.blocking, Some(blocks));
        // Retaining an interface neither manufactures its body nor admits an
        // executable call. Invocation acknowledgements and ceilings are checked
        // by the ordinary lowered-form checker.
        let refused = program.body(identity).unwrap_err();
        assert_eq!(
            refused.detail,
            "call target is not a machine declaration while reading the body of `Raw::read`"
        );
    }
}

#[test]
fn a_build_boundary_publishes_its_own_complete_service_contract() {
    let fixture = Fixture::with_scope_and_effects(true, false, false, DependencyScope::Build);
    let owner = fixture
        .typed
        .trait_definition_by_symbol(fixture.owner)
        .expect("the exact declaring trait");
    let project = |scope| {
        crate::source_state::service_declarations::projection::from_typed(
            crate::source_state::provider_declarations::ProviderPlanningContext::new(
                &fixture.typed,
                scope,
            ),
            owner,
        )
    };
    let refused = project(DependencyScope::Product)
        .err()
        .expect("the Product catalog must not claim a Build source instance");
    assert!(refused.message.contains("Raw"), "{}", refused.message);
    assert!(
        refused
            .message
            .contains("outside the Product dependency scope")
    );
    assert_eq!(
        refused.source_span,
        fixture
            .typed
            .symbols
            .symbol_provenance_source_span(fixture.owner)
    );
    let expected = project(DependencyScope::Build)
        .expect("the Build declaration has a complete schema")
        .declaration
        .declaration_commitment();
    let elaboration = crate::elaborate(
        &fixture.typed,
        crate::Compilation {
            entries: &[],
            subjects: &[],
            purpose: DependencyScope::Build,
            calling: None,
            providers: None,
            selected: &[fixture.owner, fixture.requirement],
            declaration_metadata: &[],
            bindings: &[],
            supplies: &[],
        },
    )
    .expect("ordinary declaration publication keeps the Build contract");
    let [boundary] = elaboration.module.interfaces.boundary_machines.as_slice() else {
        panic!("one selected requirement");
    };
    let published = boundary
        .declaration
        .as_ref()
        .expect("the checked declaration remains present");
    assert_eq!(published.service_declaration, expected);
    assert_ne!(published.service_declaration, [0; 32]);
}

#[test]
fn a_build_reader_cannot_nominate_its_private_boundary_as_a_product_policy() {
    use crate::read::calling::{CallingPolicySelections, SourceCallingPolicies};
    use crate::source_state::trait_definition::AppliedTraitScope;

    let fixture = Fixture::with_scope_and_effects(true, false, false, DependencyScope::Build);
    let typed = &fixture.typed;
    let owner = typed.trait_definition_by_symbol(fixture.owner).unwrap();
    let applications = [AppliedTraitScope::abstract_scope(owner).environment()];
    let selections = CallingPolicySelections {
        source: typed,
        applications: &applications,
        entries: &[],
    };
    let mut program = Program::with_captures(
        typed,
        false,
        DependencyScope::Build,
        crate::shared_reading(typed),
    );
    let mut policies = SourceCallingPolicies::default();
    let refusal = program
        .prepare_calling_policies(
            semantic_vocabulary::MachineId::new(1).unwrap(),
            Some(selections),
            &mut policies,
        )
        .expect_err("nominating a Product policy cannot consult a private Build declaration");
    assert!(
        refusal
            .detail
            .contains("outside the Product dependency scope"),
        "{}",
        refusal.detail
    );
}

#[test]
fn service_metadata_refuses_lost_provenance_in_a_tree_with_sources() {
    let fixture = Fixture::with_owner_provenance(true, false, false, DependencyScope::Build, false);
    assert!(fixture.typed.symbols.source_files().next().is_some());
    assert_eq!(
        crate::source_state::service_declarations::service_declaration_scope(
            &fixture.typed,
            fixture.owner
        ),
        Err("boundary declaration lost its retained source provenance")
    );
    assert_eq!(
        crate::source_state::service_declarations::service_declaration_scope(
            &TypedTrees::default(),
            SymbolHandle::invalid()
        ),
        Ok(DependencyScope::Product)
    );
}

/// A call runs a machine from its entry (machines.md, "Nested machines and
/// identity"). Naming the machine or its entry state selects the machine; a
/// state inside its body that is not the entry is refused as that rule, not
/// read as the machine and not reported as unsupported.
#[test]
fn a_call_runs_a_machine_from_its_entry_never_a_point_inside_it() {
    let fixture = Fixture::new(true);
    let mut program = Program::new(&fixture.typed, false);
    let app = program.machine(fixture.app).unwrap();
    let entry = fixture
        .typed
        .machine_states(fixture.typed.machine_by_symbol(fixture.helper).unwrap())[0]
        .symbol;
    for target in [fixture.helper, entry] {
        assert_eq!(
            program.call_target_symbol(app, target).unwrap(),
            fixture.helper
        );
    }
    let refused = program
        .call_target_symbol(app, fixture.inner_state)
        .unwrap_err();
    assert_eq!(
        refused.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert!(
        refused.detail.contains("runs a machine from its entry"),
        "{}",
        refused.detail
    );
}
