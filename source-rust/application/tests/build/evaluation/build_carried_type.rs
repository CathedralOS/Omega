// Integration test verifying that a consumer can pass a transitive dependency's type through its direct dependency without gaining direct field-access authority.
use super::project;

use std::process::Command;

#[test]
fn passing_a_transitive_result_keeps_its_type_without_granting_member_access() {
    let scratch = project::stage(
        "carried-result",
        &[
            (
                "supplier/build.omg",
                r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "packet_library" }; }"#,
            ),
            (
                "supplier/main.omg",
                "public data Packet [copy] { count: u32; }
         public machine packet() -> Packet reaches none { Packet { count: 41u32 } }",
            ),
            (
                "api/build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Package { name: "packet_api" };
            let registration: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../supplier" }));
        }"#,
            ),
            (
                "api/main.omg",
                r#"use {packet_library}/main.omg as packet_library;
           public machine exported_packet() -> |packet_library|::Packet reaches none { |packet_library|::packet() }
           public machine read_packet(value: |packet_library|::Packet) -> u32 reaches none { value.count }"#,
            ),
            (
                "consumer/build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Application { name: "packet_app" };
            let registration: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../api" }));
            Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
        }"#,
            ),
        ],
    );
    let root = scratch.path().join("consumer");
    let compile = |arguments: &[&str], observation| {
        let main_source = format!(
            r#"use {{packet_api}}/main.omg as packet_api;
                   machine main() crashes? Trap {{
                       let observed: u32 = {observation};
                       transition observed == 41u32 {{ true -> done(), _ -> wrong() }}
                       machine done() {{}}
                       machine wrong() crashes Trap {{ crash Trap; }}
                   }}"#
        );
        project::write(&root, &[("main.omg", &main_source)]);
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&root)
            .args(arguments)
            .arg("build.omg")
            .output()
            .unwrap()
    };
    let publish = ["--emit-psi", "app.psi", "--target", "linux_x86_64"];
    let check = ["--check", "--target", "linux_x86_64"];
    for arguments in [check.as_slice(), publish.as_slice()] {
        let carried = compile(
            arguments,
            "|packet_api|::read_packet(|packet_api|::exported_packet())",
        );
        assert!(carried.status.success(), "{carried:?}");
        let selected = compile(arguments, "|packet_api|::exported_packet().count");
        let diagnostic = String::from_utf8_lossy(&selected.stderr);
        assert!(!selected.status.success());
        assert!(
            diagnostic.contains("Packet::count")
                && diagnostic.contains("without direct dependency authority"),
            "{diagnostic}"
        );
    }
}
