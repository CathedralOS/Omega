// Unit tests for diagnostic formatting of canonical callable paths, signatures, and type identities.

use super::{callable_display_path as requirement_path, callable_display_signature, display_type};

const OWNER: &str =
    "package-owner\\(32:31ed5a8cdac79074acce8823cec1b3e85e1a2a4d42afa87343d6efc3220c7a2b\\)";

#[test]
fn requirement_path_names_the_authored_callable() {
    assert_eq!(
        requirement_path(
            "named-callable(path(Acknowledgement::ack),parameters(parameter\\(x\\)),result-dispatch())"
        ),
        "Acknowledgement::ack"
    );
    assert_eq!(
        requirement_path(
            "closed-requirement(template(named-callable(path(Parent::read),parameters())))"
        ),
        "Parent::read"
    );
    assert_eq!(requirement_path("opaque"), "opaque");
}

#[test]
fn requirement_path_looks_through_the_nominal_owner() {
    let qualified = format!(
        "named-callable(path(nominal\\({OWNER}\\,path\\(CText::length\\)\\)),parameters(parameter\\(x\\)),result-dispatch())"
    );
    assert_eq!(requirement_path(&qualified), "CText::length");
    for owner in ["toolchain-owner", "unresolved-owner"] {
        let qualified = format!(
            "named-callable(path(nominal\\({owner}\\,path\\(emit\\)\\)),parameters(),result-dispatch())"
        );
        assert_eq!(requirement_path(&qualified), "emit");
    }
}

#[test]
fn display_type_keeps_the_referent_and_nested_type_structure() {
    for (identity, expected) in [
        (
            "ref(compiler-type(atom(i64)),region(owner(schema),ordinal(1)))",
            "@i64",
        ),
        (
            "ref-mut(ref(compiler-type(atom(i64)),region(owner(schema),ordinal(1))),region(owner(schema),ordinal(0)))",
            "@mutable @i64",
        ),
        (
            "ref-write(named(name(Bucket)),region(owner(schema),ordinal(0)))",
            "@write Bucket",
        ),
        ("ref-mut(named(name(Bucket)))", "@mutable Bucket"),
        ("ref(named(name(Bucket)))", "@Bucket"),
        (
            "mut-ref(named(name(Bucket)))",
            "mut-ref(named(name(Bucket)))",
        ),
        (
            "ref(mutable(yes),named(name(Bucket)))",
            "ref(mutable(yes),named(name(Bucket)))",
        ),
        (
            "ref(mutable(no),named(name(Bucket)))",
            "ref(mutable(no),named(name(Bucket)))",
        ),
        (
            "ref-write(named(name(Bucket)),other(1))",
            "ref-write(named(name(Bucket)),other(1))",
        ),
        (
            "parameter(mutable(no),const(yes),slice(ref(named(name(Record)))))",
            "const [@Record]",
        ),
        (
            "array(slice(array(ref-mut(named(name(Item))),literal(7))),literal(4))",
            "[[[@mutable Item; 7]]; 4]",
        ),
        (
            "ref\\(array\\(named\\(name\\(u8\\)\\)\\,literal\\(16\\)\\)\\)",
            "@[u8; 16]",
        ),
        ("ref(one,two,three)", "ref(one,two,three)"),
        ("array(named(name(Item)))", "array(named(name(Item)))"),
        (
            "parameter(mutable(no),const(no))",
            "parameter(mutable(no),const(no))",
        ),
        (
            "opaque(ref(array(named(name(u8)),literal(16))))",
            "opaque(ref(array(named(name(u8)),literal(16))))",
        ),
    ] {
        assert_eq!(display_type(identity), expected, "{identity}");
    }
}

#[test]
fn requirement_path_uses_the_enclosing_machines_name() {
    assert_eq!(
        requirement_path(
            "named-callable(path(nominal\\(toolchain-owner\\,path\\(work.omg::nested-machine\\(owner\\(nominal\\(toolchain-owner\\,path\\(work.omg::nested-machine\\(owner\\(path\\(outer\\)\\)\\,name\\(mid#8\\)\\)\\)\\)\\)\\,name\\(leaf\\)\\)\\)\\)),parameters())"
        ),
        "work.omg::mid::leaf"
    );
}

#[test]
fn requirement_path_renders_what_it_cannot_unwrap_as_written() {
    assert_eq!(
        requirement_path("named-callable(path(Gui::window_create"),
        "named-callable(path(Gui::window_create"
    );
    assert_eq!(
        requirement_path("named-callable(path(nominal\\(toolchain-owner\\)),parameters())"),
        "nominal(toolchain-owner)"
    );
}

#[test]
fn callable_display_signature_formats_specialized_and_plain_callables() {
    let specialized = "named-callable(path(nominal\\(package-owner\\(32:1ed464b476bc7018cf39a5fc9627591a0003b11593668e2370b4e6d3e519e2df\\)\\,path\\(macos_gui.omg::ObjectiveC::send_byte_string\\)\\)),parameters(closed-requirement\\(template\\(named-callable\\\\\\(path\\\\\\(nominal\\\\\\\\\\\\\\(package-owner\\\\\\\\\\\\\\(32:1ed464b476bc7018cf39a5fc9627591a0003b11593668e2370b4e6d3e519e2df\\\\\\\\\\\\\\)\\\\\\\\\\\\\\,path\\\\\\\\\\\\\\(macos_gui.omg::ObjectiveC::send_byte_string\\\\\\\\\\\\\\)\\\\\\\\\\\\\\)\\\\\\)\\\\\\,parameters\\\\\\(\\\\\\)\\\\\\)\\)\\,local-arguments\\(index-expression\\(integer\\(16\\)\\)\\)\\,parameters\\(parameter\\\\\\(mutable\\\\\\(no\\\\\\)\\\\\\,const\\\\\\(no\\\\\\)\\\\\\,named\\\\\\(name\\\\\\(u64\\\\\\)\\\\\\)\\\\\\)\\,parameter\\\\\\(mutable\\\\\\(no\\\\\\)\\\\\\,const\\\\\\(no\\\\\\)\\\\\\,named\\\\\\(name\\\\\\(u64\\\\\\)\\\\\\)\\\\\\)\\,parameter\\\\\\(mutable\\\\\\(no\\\\\\)\\\\\\,const\\\\\\(no\\\\\\)\\\\\\,ref\\\\\\(array\\\\\\(named\\\\\\(name\\\\\\(u8\\\\\\)\\\\\\)\\\\\\,literal\\\\\\(16\\\\\\)\\\\\\)\\\\\\)\\\\\\)\\)\\)),result-dispatch())";
    assert_eq!(
        callable_display_signature(specialized),
        "macos_gui.omg::ObjectiveC::send_byte_string<16>(u64, u64, @[u8; 16])"
    );

    let plain = format!(
        "named-callable(path(nominal\\({OWNER}\\,path\\(macos_gui.omg::ObjectiveC::get_class\\)\\)),parameters(parameter\\(mutable\\(no\\)\\,const\\(no\\)\\,ref\\(array\\(named\\(name\\(u8\\)\\)\\,literal\\(256\\)\\)\\)\\)),result-dispatch())"
    );
    assert_eq!(
        callable_display_signature(&plain),
        "macos_gui.omg::ObjectiveC::get_class(@[u8; 256])"
    );
}

#[test]
fn display_type_formats_primitives_arrays_and_nominals() {
    assert_eq!(display_type("named(name(u64))"), "u64");
    assert_eq!(
        display_type(
            "parameter(mutable(yes),const(no),ref-mut(compiler-type(atom(u8)),region(owner(schema),ordinal(0))))"
        ),
        "@mutable u8"
    );
    assert_eq!(
        display_type("parameter(mutable(yes),const(no),ref-write(compiler-type(atom(u8))))"),
        "@write u8"
    );
    assert_eq!(
        display_type("ref(array(named(name(u8)),literal(16)))"),
        "@[u8; 16]"
    );
    assert_eq!(
        display_type("ref(array(named(name(u8)),const-parameter($T0)))"),
        "@[u8; $T0]"
    );
    assert_eq!(
        display_type(&format!(
            "named(name(nominal({OWNER},path(windows_gui_host.omg::WindowsMessage))))"
        )),
        "windows_gui_host.omg::WindowsMessage"
    );
}

#[test]
fn requirement_path_unwraps_nested_machines() {
    let nested = format!(
        "named-callable(path(nominal\\({OWNER}\\,path\\(windows.omg::nested-machine\\(owner\\(nominal\\({OWNER}\\,path\\(windows.omg::windows_loop\\)\\)\\)\\,name\\(draw\\)\\)\\)\\)),parameters(),result-dispatch())"
    );
    assert_eq!(requirement_path(&nested), "windows.omg::windows_loop::draw");
}

#[test]
fn requirement_path_keeps_long_names_and_uses_only_immediate_fields() {
    let file = "module_".repeat(78) + "src.omg";
    let owner = "loop_".repeat(64) + "owner";
    let identity = format!(
        "named-callable(path(nominal\\(toolchain-owner\\,path\\({file}::nested-machine\\(owner\\(path\\(compiler::{owner}#1\\)\\)\\,name\\(leaf\\)\\)\\)\\)),parameters())"
    );
    assert_eq!(
        requirement_path(&identity),
        format!("{file}::{owner}::leaf")
    );
    assert_eq!(
        requirement_path(
            "named-callable(path(nominal\\(owner\\(path\\(wrong\\)\\)\\,path\\(right\\)\\)),parameters())"
        ),
        "right"
    );
    assert_eq!(
        requirement_path(
            "named-callable(path(nominal\\(toolchain-owner\\,path\\(source.omg::nested-machine\\(owner\\(named\\(name\\(owner_scope#12\\)\\)\\)\\,name\\(nested_body\\)\\)\\)\\)),parameters())"
        ),
        "source.omg::owner_scope::nested_body"
    );
    for raw in ["named(name(opaque))", "named-callable(path(incomplete\\,"] {
        assert!(matches!(requirement_path(raw), std::borrow::Cow::Borrowed(value) if value == raw));
    }
}

#[test]
fn requirement_path_unwraps_side_table_nominal_owner_and_ordinal() {
    let unescaped = "side_table::nominal(package-owner(32:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef),path(main.omg::release::entry))#1501";
    assert_eq!(requirement_path(unescaped), "main.omg::release::entry");
    let wrapped = format!(
        "named-callable(path(side_table::nominal\\({OWNER}\\,path\\(main.omg::release::entry\\)\\)#1501),parameters())"
    );
    assert_eq!(requirement_path(&wrapped), "main.omg::release::entry");
    let prefixed = "machine side_table::nominal(package-owner(32:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef),path(main.omg::release::entry))#1501";
    assert_eq!(requirement_path(prefixed), "main.omg::release::entry");
    let no_ordinal = "side_table::nominal(toolchain-owner,path(main.omg::release::entry))";
    assert_eq!(requirement_path(no_ordinal), "main.omg::release::entry");
    let malformed = "side_table::nominal(toolchain-owner";
    assert_eq!(requirement_path(malformed), malformed);
}
