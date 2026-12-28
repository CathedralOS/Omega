use std::fmt::Write;
use std::path::Path;

pub struct Probe {
    pub module: String,
    pub name: String,
    pub wrapper: String,
    pub width: usize,
    signature: String,
}

impl Probe {
    pub fn returns_four_bytes(&self) -> bool {
        self.signature.contains("-> [u8; 4]")
    }
}

fn shape(text: &str) -> Option<usize> {
    let (element, count) = text.split_once('x')?;
    let bits = element
        .strip_prefix(['i', 'u', 'f'])?
        .parse::<usize>()
        .ok()?;
    Some(bits * count.parse::<usize>().ok()?)
}

pub fn inventory(root: &Path) -> Vec<Probe> {
    let mut probes = Vec::new();
    for entry in std::fs::read_dir(root).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "omg") {
            continue;
        }
        let module = path.file_stem().unwrap().to_str().unwrap();
        let source = std::fs::read_to_string(&path).unwrap();
        // Ask the compiler which root items are public. Comments, attributes and
        // line breaks cannot make a declaration disappear from the denominator.
        let tokens = source_lexer::lex_unit_reusing(&source, &mut Default::default()).unwrap();
        let mut syntax = syntax_trees::SyntaxTrees::new(Default::default());
        let roots = source_parser::parse_into(&mut syntax, Default::default(), &tokens).unwrap();
        for item in roots.items {
            let Some(machine) = syntax
                .root_item(item)
                .as_machine()
                .filter(|machine| machine.is_public)
            else {
                continue;
            };
            let name = machine.name.as_str(&syntax);
            let start = machine.name.source_span().span.start;
            let signature = source[start..]
                .split_once('{')
                .expect("SIMD machine body")
                .0;
            let width = match module {
                "simd" => shape(name).unwrap_or_else(|| panic!("unknown SIMD constructor: {name}")),
                "mask" => name
                    .rsplit('_')
                    .find_map(shape)
                    .unwrap_or_else(|| panic!("unknown mask SIMD shape: {name}")),
                "aes" | "sha256" | "transpose" => 128,
                "bit_manipulation" | "crc32c" => 0,
                _ => shape(module).unwrap_or_else(|| panic!("unknown SIMD shape: {module}")),
            };
            probes.push(Probe {
                module: module.into(),
                name: name.into(),
                wrapper: format!("audit_{module}_{name}"),
                width,
                signature: signature
                    .lines()
                    .map(|line| line.split("//").next().unwrap())
                    .collect::<Vec<_>>()
                    .join("\n"),
            });
        }
    }
    probes.sort_by(|left, right| (&left.module, &left.name).cmp(&(&right.module, &right.name)));
    assert!(!probes.is_empty());
    probes
}

fn scalar(element: &str) -> String {
    match element {
        "bool" | "bool8" => "true".into(),
        "f32" | "f64" => format!("1.0{element}"),
        _ => format!("0{element}"),
    }
}

fn array(element: &str, count: &str) -> String {
    format!(
        "[{}]",
        vec![scalar(element); count.parse().unwrap()].join(",")
    )
}

fn initializer(ty: &str) -> String {
    if let Some(inner) = ty.strip_prefix('[') {
        let (element, count) = inner.trim_end_matches(']').split_once("; ").unwrap();
        return array(element, count);
    }
    if ty == "|simd|::Rows4x4" {
        let row = initializer("|simd|::Lanes<i16, 8>");
        return format!("{ty} {{ row0: {row}, row1: {row}, row2: {row}, row3: {row} }}");
    }
    let (constructor, shape) = ty.split_once('<').unwrap();
    let (element, count) = shape.trim_end_matches('>').split_once(", ").unwrap();
    let field = if constructor == "|mask|::Mask" {
        "lanes"
    } else {
        "values"
    };
    format!("{constructor} {{ {field}: {} }}", array(element, count))
}

#[derive(Default)]
struct Inputs(Vec<String>);

impl Inputs {
    fn argument(&mut self, value_type: &str) -> String {
        let Some(referent) = value_type.strip_prefix('@') else {
            return scalar(value_type);
        };
        let mutable = referent.starts_with("mutable ");
        let mut owned = referent.trim_start_matches("mutable ").to_string();
        let slice = owned.starts_with('[') && !owned.contains(';');
        if slice {
            owned = owned.replace(']', "; 64]");
        }
        let index = self
            .0
            .iter()
            .position(|item| item == &owned)
            .unwrap_or_else(|| {
                self.0.push(owned);
                self.0.len() - 1
            });
        let access = if mutable { "@mutable " } else { "@" };
        let suffix = if slice { "[..]" } else { "" };
        format!("{access}arg{index}{suffix}")
    }
}

pub fn program(probes: &[Probe]) -> String {
    let mut source = "use {hardware}/simd/simd.omg;\nuse {hardware}/simd/mask.omg;\n".to_string();
    let mut main = String::new();
    // Bound the caller's live ranges and proof state to one module.
    for group in probes.chunk_by(|left, right| left.module == right.module) {
        let module = &group[0].module;
        if module != "mask" && module != "simd" {
            writeln!(source, "use {{hardware}}/simd/{module}.omg;").unwrap();
        }
        writeln!(main, "exercise_{module}();").unwrap();
        let mut calls = String::new();
        let mut inputs = Inputs::default();
        for probe in group {
            let Probe {
                module,
                name,
                wrapper,
                signature,
                ..
            } = probe;
            let (head, tail) = signature.split_once('(').unwrap();
            let (params, rest) = tail.split_once(')').unwrap();
            let qualify = |text: &str| {
                if module == "mask" {
                    text.replace("Mask<", "|mask|::Mask<")
                } else if module == "simd" {
                    text.replace("Lanes<", "|simd|::Lanes<")
                } else {
                    text.to_string()
                }
            };
            let params = qualify(params);
            let mut names = Vec::new();
            let mut arguments = Vec::new();
            for line in params
                .lines()
                .map(str::trim)
                .filter(|line| !line.is_empty())
            {
                let (parameter, ty) = line.trim_end_matches(',').split_once(": ").unwrap();
                names.push(parameter);
                arguments.push(inputs.argument(ty));
            }
            let result = qualify(rest.lines().next().unwrap().trim());
            let requirements = rest
                .lines()
                .map(str::trim)
                .find(|line| line.starts_with("requires "))
                .unwrap_or("");
            let (generic, requirements) = if head.contains('<') {
                ("::<1u64>", "")
            } else {
                ("", requirements)
            };
            let end = if result.is_empty() { ";" } else { "" };
            let discard = if result.is_empty() { "" } else { "_ = " };
            // Taking a callable value preserves the body even if the entry is optimized.
            writeln!(
                source,
                "data Callback_{wrapper} = machine({params}) {result} {requirements} crashes? Trap;"
            )
            .unwrap();
            writeln!(calls, "let call_{wrapper}: Callback_{wrapper} = {wrapper};").unwrap();
            writeln!(
                source,
                "machine {wrapper}({params}) {result} {requirements} crashes? Trap {{ \
             |{module}|::{name}{generic}({}){end} }}",
                names.join(",")
            )
            .unwrap();
            writeln!(
                calls,
                "{discard}invoke call_{wrapper}({});",
                arguments.join(",")
            )
            .unwrap();
        }
        writeln!(source, "machine exercise_{module}() crashes? Trap {{").unwrap();
        for (index, ty) in inputs.0.iter().enumerate() {
            writeln!(source, "mutable arg{index}: {ty} = {};", initializer(ty)).unwrap();
        }
        writeln!(source, "{calls}}}").unwrap();
    }
    writeln!(source, "public machine main() crashes? Trap {{\n{main}}}").unwrap();
    source
}
