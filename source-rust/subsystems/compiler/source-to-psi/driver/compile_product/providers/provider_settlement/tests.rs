//! Check which defaults settlement predicts before the first preparation.
//! Settlement confirms a prediction on the lowered walk; these tests pin what
//! the prediction itself reads from the typed source.
use super::{ChosenDefaultLayout, predict_default_layouts};
use crate::compile_product::provider_declarations::{
    ProviderPlanningContext, ProviderSelection, TargetProviderDefaults, retain_provider_defaults,
};
use std::sync::Arc;

const TARGETS: [&str; 2] = ["linux_x86_64", "windows_x86_64"];

// `Native` supplies `Service`, and its body calls `Host`, which `NativeHost`
// supplies: a target reaches `NativeHost` only through `Native`'s body. No
// entry reaches `Spare`. The defaults name `Host` before `Service`.
const PROVIDERS: &str = "public boundary trait Service {\n    machine go() reaches none;\n}\npublic boundary trait Host {\n    machine put() reaches none;\n}\npublic boundary trait Spare {\n    machine idle() reaches none;\n}\npublic Native satisfies Service {\n    machine go() reaches none {\n        Host::put();\n    }\n}\npublic NativeHost satisfies Host {\n    machine put() reaches none {}\n}\npublic SpareHost satisfies Spare {\n    machine idle() reaches none {}\n}\n";
const DEFAULTS: &str = "data Defaults {}\nmachine Defaults::provider_defaults(defaults: @mutable Defaults) {\n    Defaults::select_provider::<Host, NativeHost>(defaults);\n    Defaults::select_provider::<Service, Native>(defaults);\n    Defaults::select_provider::<Spare, SpareHost>(defaults);\n}\n";
// A second default for `Service`, so the two compete on every target.
const COMPETING: &str = "public Other satisfies Service {\n    machine go() reaches none {}\n}\ndata OtherDefaults {}\nmachine OtherDefaults::provider_defaults(defaults: @mutable OtherDefaults) {\n    OtherDefaults::select_provider::<Service, Other>(defaults);\n}\n";
const REACHES: &str = "machine main() {\n    Service::go();\n}\n";

struct Fixture {
    typed: crate::source_state::TypedTrees,
    entry: symbols::SymbolHandle,
    defaults: Vec<TargetProviderDefaults>,
}

fn package() -> semantic_vocabulary::PackageKeyIdentity {
    semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]).unwrap()
}

fn typed(supplied: &str, program: &str) -> Fixture {
    let mut sources = crate::representations::source_inputs::SourceMap::default();
    let mut roots = Vec::new();
    for (path, text, origin) in [
        (
            "program/main.omg",
            program,
            source_admission::SourceOrigin::User,
        ),
        (
            "program/provider.omg",
            supplied,
            source_admission::SourceOrigin::Toolchain,
        ),
    ] {
        let id = sources
            .add_checked_instance(
                path.into(),
                text,
                "program".into(),
                Some(package()),
                origin,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        roots.push(id);
    }
    let primary = roots[0];
    let parsed = crate::ParsedStageSources::parse(Arc::new(sources), roots, Vec::new())
        .expect("parse the fixture");
    let request = parsed
        .into_request(
            TARGETS[0],
            source_provenance::DependencyScope::Product,
            primary,
        )
        .expect("request the fixture");
    let typed = crate::test_support::type_authored_source_for_test(
        request,
        &mut crate::CompileTimings::default(),
    )
    .expect("type the fixture");
    let defaults = retain_provider_defaults(ProviderPlanningContext::new(
        &typed,
        source_provenance::DependencyScope::Product,
    ))
    .expect("harvest source defaults");
    let entry = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "main")
        .expect("source main")
        .symbol;
    Fixture {
        typed,
        entry,
        defaults,
    }
}

fn predict(fixture: &Fixture, build: &[ProviderSelection]) -> Vec<(String, String)> {
    names(&predict_default_layouts(
        &fixture.typed,
        &[fixture.entry],
        &TARGETS,
        build,
        &[],
        &fixture.defaults,
    ))
}

fn names(layouts: &[ChosenDefaultLayout]) -> Vec<(String, String)> {
    layouts
        .iter()
        .map(|layout| {
            (
                layout.target.clone(),
                layout.selection.provider_type.authored_path.clone(),
            )
        })
        .collect()
}

fn on_every_target(providers: &[&str]) -> Vec<(String, String)> {
    TARGETS
        .iter()
        .flat_map(|target| {
            providers
                .iter()
                .map(|provider| ((*target).to_owned(), (*provider).to_owned()))
        })
        .collect()
}

fn default_named<'a>(fixture: &'a Fixture, provider: &str) -> &'a ProviderSelection {
    fixture
        .defaults
        .iter()
        .flat_map(|row| &row.selections)
        .find(|selection| selection.provider_type.authored_path == provider)
        .expect("the fixture declares this default")
}

/// The prediction follows `Native`'s body to `Host`, as settlement does only
/// after a second preparation, and lists each target's defaults in the order
/// the source declares them, not the order it found them.
#[test]
fn a_default_reached_only_through_another_defaults_body_is_predicted() {
    let fixture = typed(&format!("{PROVIDERS}{DEFAULTS}"), REACHES);
    assert_eq!(
        predict(&fixture, &[]),
        on_every_target(&["NativeHost", "Native"])
    );
}

#[test]
fn a_later_trait_member_reaches_every_requirement_in_its_provider_body() {
    let providers = "public boundary trait Service {
    machine first() reaches none;
    machine go() reaches none;
}
public boundary trait Host {
    machine put() reaches none;
}
public boundary trait Spare {
    machine idle() reaches none;
}
public Native satisfies Service {
    machine first() reaches none {}
    machine go() reaches none {
        Spare::idle();
        Host::put();
        Spare::idle();
    }
}
public NativeHost satisfies Host {
    machine put() reaches none {}
}
public SpareHost satisfies Spare {
    machine idle() reaches none {}
}
";
    let fixture = typed(&format!("{providers}{DEFAULTS}"), REACHES);
    let service = default_named(&fixture, "Native");
    let supply = super::selected_supplies(service).next().unwrap();
    let owner = fixture
        .typed
        .trait_definition_by_symbol(supply.slot)
        .unwrap();
    let [first, go] = fixture
        .typed
        .trait_machine_signatures(owner)
        .as_array()
        .unwrap();
    assert!(
        supply
            .requirements(&fixture.typed)
            .eq([first.symbol, go.symbol])
    );
    let direct = crate::source_state::trait_definition::Supply {
        slot: go.symbol,
        ..supply
    };
    assert!(direct.requirements(&fixture.typed).eq([go.symbol]));

    assert_eq!(
        predict(&fixture, &[]),
        on_every_target(&["NativeHost", "Native", "SpareHost"])
    );
    assert_eq!(
        predict(&fixture, std::slice::from_ref(service)),
        on_every_target(&["NativeHost", "SpareHost"])
    );
}

/// The same source with an entry that calls nothing predicts no default, so
/// no default's layout is prepared before a target chooses it.
#[test]
fn an_entry_that_reaches_no_requirement_predicts_nothing() {
    let fixture = typed(&format!("{PROVIDERS}{DEFAULTS}"), "machine main() {\n}\n");
    assert_eq!(predict(&fixture, &[]), Vec::new());
}

/// A Build selection outranks the default for its slot, so that default is
/// not predicted. The prediction still follows the selected provider's body.
#[test]
fn a_build_selection_outranks_the_default_but_its_body_is_followed() {
    let fixture = typed(&format!("{PROVIDERS}{DEFAULTS}"), REACHES);
    let build = default_named(&fixture, "Native").clone();
    assert_eq!(
        predict(&fixture, std::slice::from_ref(&build)),
        on_every_target(&["NativeHost"])
    );
}

/// Two defaults for one slot compete, so settlement chooses neither and the
/// prediction follows neither body.
#[test]
fn competing_defaults_predict_neither_provider() {
    let fixture = typed(&format!("{PROVIDERS}{DEFAULTS}{COMPETING}"), REACHES);
    assert_eq!(predict(&fixture, &[]), Vec::new());
}

/// A default keyed to one target is predicted only there.
#[test]
fn a_target_keyed_default_is_predicted_only_on_its_target() {
    let mut fixture = typed(&format!("{PROVIDERS}{DEFAULTS}"), REACHES);
    for row in &mut fixture.defaults {
        row.target = Some(TARGETS[1].to_owned());
    }
    assert_eq!(
        predict(&fixture, &[]),
        vec![
            (TARGETS[1].to_owned(), "NativeHost".to_owned()),
            (TARGETS[1].to_owned(), "Native".to_owned()),
        ]
    );
}

#[test]
fn layout_scopes_keep_build_order_and_only_chosen_defaults_for_each_target() {
    use crate::compile_product::{
        layout_scopes::layout_target_scopes, source_targets::SourceTarget,
    };
    use semantic_vocabulary::{
        ProgramEntrySchema, ProgramEntrySourceContract, source_selections::ProductTarget,
    };

    let fixture = typed(&format!("{PROVIDERS}{DEFAULTS}"), REACHES);
    let mut targets = TARGETS.map(|name| SourceTarget {
        name,
        entry: ProgramEntrySourceContract {
            owner: name,
            slot_name: "ProgramEntry",
            schema: ProgramEntrySchema::HostedApplication,
            semantic_arrival_requirement: "core::ProgramEntry::run",
            visible_parameters: &[],
        },
        boundary_schema: None,
        alternate_entries: Vec::new(),
        entry_contract: None,
        layout: None,
        address_model: None,
        cpu_feature_policies: None,
        numeric_support: language_core::float_operations::NumericTargetCapabilities {
            target: name,
            operations: Vec::new(),
        },
    });
    targets[0].layout = Some(Default::default());
    let mut global = default_named(&fixture, "Native").clone();
    global.target = None;
    let mut windows = default_named(&fixture, "NativeHost").clone();
    windows.target = Some(ProductTarget::WindowsX86_64);
    let checked = [TARGETS[1]];
    let fallback = layout_target_scopes(
        &fixture.typed,
        &[],
        std::slice::from_ref(&global),
        &[],
        &[],
        &targets,
        &checked,
    )
    .unwrap();
    assert_eq!(fallback.len(), 2);
    for (scope, target) in fallback.iter().zip(TARGETS) {
        assert_eq!(scope.target, target);
        assert_eq!(scope.checks_subject, target == TARGETS[1]);
        assert_eq!(scope.provider_declarations, std::slice::from_ref(&global));
    }

    let chosen = |selection: &ProviderSelection| ChosenDefaultLayout {
        target: TARGETS[0].to_owned(),
        selection: selection.clone(),
    };
    let spare = default_named(&fixture, "SpareHost");
    let defaults = [chosen(&global), chosen(spare), chosen(spare)];
    let build = [global.clone(), windows, global.clone()];
    let scopes = layout_target_scopes(
        &fixture.typed,
        &[],
        &build,
        &defaults,
        &[],
        &targets,
        &checked,
    )
    .unwrap();
    assert_eq!(scopes.len(), 2);
    assert_eq!(scopes[0].target, TARGETS[1]);
    assert_eq!(scopes[0].provider_declarations, build);
    assert_eq!(scopes[1].target, TARGETS[0]);
    assert_eq!(
        scopes[1].provider_declarations,
        [global.clone(), global, spare.clone()]
    );
}

#[test]
fn selected_supplies_follow_every_operator_coordinate_in_canonical_order() {
    use provider_choice_inputs::{
        ProviderOperatorFamilyCoordinate, ProviderOperatorFamilySelection, ProviderSelectionSubject,
    };
    use symbols::SymbolHandle;

    let fixture = typed(&format!("{PROVIDERS}{DEFAULTS}"), REACHES);
    let mut selection = default_named(&fixture, "Native").clone();
    let provider = selection.provider_type.symbol;
    {
        let mut supplies = super::selected_supplies(&selection);
        assert_eq!(supplies.next().unwrap().provider, provider);
        assert!(supplies.next().is_none());
    }
    let coordinates = (1..=5)
        .rev()
        .map(|index| ProviderOperatorFamilyCoordinate {
            symbol: SymbolHandle::from_parts(index, 1),
            requirement_identity: format!("operation-{index}"),
            static_parameter_count: 0,
        })
        .collect();
    selection.subject = ProviderSelectionSubject::BoundaryOperatorFamily(
        ProviderOperatorFamilySelection::new(
            None,
            "operators".into(),
            "operators".into(),
            coordinates,
        )
        .unwrap(),
    );
    let mut supplies = super::selected_supplies(&selection);
    for index in 1..=5 {
        let supply = supplies.next().expect("all coordinates are supplied");
        assert_eq!(supply.slot, SymbolHandle::from_parts(index, 1));
        assert_eq!(supply.provider, provider);
    }
    assert!(supplies.next().is_none());
}

#[test]
fn a_chain_of_seventeen_defaults_is_predicted_in_declaration_order() {
    use std::fmt::Write;

    let mut source = String::new();
    for index in 1..=17 {
        writeln!(
            source,
            "public boundary trait Service{index} {{ machine go() reaches none; }}"
        )
        .unwrap();
        writeln!(
            source,
            "public Native{index} satisfies Service{index} {{ machine go() reaches none {{"
        )
        .unwrap();
        if index < 17 {
            writeln!(source, "Service{}::go();", index + 1).unwrap();
        }
        source.push_str("}\n}\n");
    }
    source.push_str(
        "data Defaults {}\nmachine Defaults::provider_defaults(defaults: @mutable Defaults) {\n",
    );
    for index in (1..=17).rev() {
        writeln!(
            source,
            "Defaults::select_provider::<Service{index}, Native{index}>(defaults);"
        )
        .unwrap();
    }
    source.push_str("}\n");
    let fixture = typed(&source, "machine main() { Service1::go(); }\n");
    let expected = TARGETS
        .into_iter()
        .flat_map(|target| {
            (1..=17)
                .rev()
                .map(move |index| (target.to_owned(), format!("Native{index}")))
        })
        .collect::<Vec<_>>();
    assert_eq!(predict(&fixture, &[]), expected);
}

#[test]
fn side_table_predict_default_layouts_follows_transitive_reach_and_respects_outranking() {
    use super::predict_default_layouts_from_side_tables;
    use crate::compile_product::provider_choices::SideTableTargetProviderDefaults;
    use crate::compile_product::provider_declarations::{
        SideTableProviderSelection, SideTableProviderSelectionIdentity,
    };
    use symbol_resolved_trees::side_table::SymbolId;

    let main_sym = SymbolId::from_zero_based(0);
    let service_slot = SymbolId::from_zero_based(1);
    let host_slot = SymbolId::from_zero_based(2);
    let spare_slot = SymbolId::from_zero_based(3);
    let native_provider = SymbolId::from_zero_based(4);
    let native_host_provider = SymbolId::from_zero_based(5);
    let spare_provider = SymbolId::from_zero_based(6);
    let competing_provider = SymbolId::from_zero_based(7);

    let selection =
        |slot, slot_name: &str, provider, provider_name: &str| SideTableProviderSelection {
            subject: SideTableProviderSelectionIdentity {
                symbol: slot,
                path: slot_name.to_owned(),
            },
            provider: SideTableProviderSelectionIdentity {
                symbol: provider,
                path: provider_name.to_owned(),
            },
            target: None,
            source_span: source_text::SourceSpan::default(),
        };
    let host_default = selection(host_slot, "Host", native_host_provider, "NativeHost");
    let service_default = selection(service_slot, "Service", native_provider, "Native");
    let spare_default = selection(spare_slot, "Spare", spare_provider, "SpareHost");
    let defaults = vec![SideTableTargetProviderDefaults {
        target: None,
        machines: Vec::new(),
        selections: vec![host_default.clone(), service_default.clone(), spare_default],
    }];

    // Graph: main -> Service; Native -> Host. Spare is unreached.
    let deps = |symbol: SymbolId| -> Vec<SymbolId> {
        if symbol == main_sym {
            vec![service_slot]
        } else if symbol == native_provider {
            vec![host_slot]
        } else {
            Vec::new()
        }
    };

    // Positive: predicts NativeHost then Native (declaration order) on every target, skips Spare.
    let predicted =
        predict_default_layouts_from_side_tables(&[main_sym], &TARGETS, &[], &[], &defaults, deps);
    let predicted_names: Vec<(String, String)> = predicted
        .iter()
        .map(|layout| {
            (
                layout.target.clone(),
                layout.selection.provider.path.clone(),
            )
        })
        .collect();
    assert_eq!(predicted_names, on_every_target(&["NativeHost", "Native"]));

    // Outranking: Build selection for Service suppresses Service default, still follows Native -> Host.
    let predicted_with_build = predict_default_layouts_from_side_tables(
        &[main_sym],
        &TARGETS,
        std::slice::from_ref(&service_default),
        &[],
        &defaults,
        deps,
    );
    let build_names: Vec<(String, String)> = predicted_with_build
        .iter()
        .map(|layout| {
            (
                layout.target.clone(),
                layout.selection.provider.path.clone(),
            )
        })
        .collect();
    assert_eq!(build_names, on_every_target(&["NativeHost"]));

    // Negative twin: competing defaults for Service predict neither Service nor transitive Host.
    let mut competing_defaults = defaults.clone();
    competing_defaults.push(SideTableTargetProviderDefaults {
        target: None,
        machines: Vec::new(),
        selections: vec![selection(
            service_slot,
            "Service",
            competing_provider,
            "Other",
        )],
    });
    let competing_predicted = predict_default_layouts_from_side_tables(
        &[main_sym],
        &TARGETS,
        &[],
        &[],
        &competing_defaults,
        deps,
    );
    assert!(competing_predicted.is_empty());
}
