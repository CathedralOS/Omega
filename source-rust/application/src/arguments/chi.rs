// Argument parser for `omega chi <action>`.
//
// Exposes the hosted Chi compiler (`admit`, `compile-psi`, `compile-native`,
// and `compile-provider`) on the single `omega` CLI so standalone native
// programs and tools can compile raw `CHI0` wire artifacts deterministically.

use super::{Arguments, set_once, take_text, take_value};
use std::path::PathBuf;

pub(crate) const USAGE: &str = "usage:
  omega chi admit [--target <name>] <file.chi>
  omega chi compile-psi [--target <name>] --output <artifact.psi> <file.chi>
  omega chi compile-native [--target <name>] --output <image.bin> <file.chi>
  omega chi compile-provider [--target <name>] --output <image.bin> --wire <desc.bin> <file.chi>";

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ChiAction {
    Admit,
    CompilePsi {
        output_path: PathBuf,
    },
    CompileNative {
        output_path: PathBuf,
    },
    CompileProvider {
        native_output_path: PathBuf,
        description_output_path: PathBuf,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ChiArguments {
    pub input_path: PathBuf,
    pub target_name: Option<String>,
    pub action: ChiAction,
}

pub(super) fn parse_arguments(arguments: &mut Arguments) -> Result<Option<ChiArguments>, String> {
    let Some(action_token) = arguments.next_argument() else {
        return Err("omega chi requires an action (admit, compile-psi, compile-native, or compile-provider)".into());
    };
    let Some(action_name) = action_token.to_str() else {
        return Err("omega chi action must be UTF-8".into());
    };
    if action_name == "--help" {
        return Ok(None);
    }

    let kind = match action_name {
        "admit" => ActionKind::Admit,
        "compile-psi" => ActionKind::CompilePsi,
        "compile-native" => ActionKind::CompileNative,
        "compile-provider" => ActionKind::CompileProvider,
        other => {
            return Err(format!(
                "unknown omega chi action `{other}`; expected admit, compile-psi, compile-native, or compile-provider"
            ));
        }
    };

    let mut input_path: Option<PathBuf> = None;
    let mut output_path: Option<PathBuf> = None;
    let mut description_output_path: Option<PathBuf> = None;
    let mut target_name: Option<String> = None;

    while let Some(token) = arguments.next_argument() {
        let Some(flag) = token.to_str() else {
            set_once(&mut input_path, "chi input file", || {
                Ok(PathBuf::from(token))
            })?;
            continue;
        };
        match flag {
            "--help" => return Ok(None),
            "--output" => {
                if kind == ActionKind::Admit {
                    return Err("--output is not accepted by `omega chi admit`".to_string());
                }
                set_once(&mut output_path, "--output", || {
                    take_value(arguments, "--output").map(PathBuf::from)
                })?;
            }
            "--wire" => {
                if kind != ActionKind::CompileProvider {
                    return Err(
                        "--wire is only accepted by `omega chi compile-provider`".to_string()
                    );
                }
                set_once(&mut description_output_path, "--wire", || {
                    take_value(arguments, "--wire").map(PathBuf::from)
                })?;
            }
            "--target" => {
                set_once(&mut target_name, "--target", || {
                    take_text(arguments, "--target")
                })?;
            }
            unexpected if unexpected.starts_with('-') => {
                return Err(format!(
                    "unexpected option `{unexpected}` for `omega chi {action_name}`"
                ));
            }
            positional => {
                set_once(&mut input_path, "chi input file", || {
                    Ok(PathBuf::from(positional))
                })?;
            }
        }
    }

    let input_path =
        input_path.ok_or_else(|| format!("`omega chi {action_name}` requires <file.chi>"))?;
    let action = match kind {
        ActionKind::Admit => ChiAction::Admit,
        ActionKind::CompilePsi => ChiAction::CompilePsi {
            output_path: output_path.ok_or_else(|| {
                "`omega chi compile-psi` requires --output <artifact.psi>".to_owned()
            })?,
        },
        ActionKind::CompileNative => ChiAction::CompileNative {
            output_path: output_path.ok_or_else(|| {
                "`omega chi compile-native` requires --output <image.bin>".to_owned()
            })?,
        },
        ActionKind::CompileProvider => ChiAction::CompileProvider {
            native_output_path: output_path.ok_or_else(|| {
                "`omega chi compile-provider` requires --output <image.bin>".to_owned()
            })?,
            description_output_path: description_output_path.ok_or_else(|| {
                "`omega chi compile-provider` requires --wire <desc.bin>".to_owned()
            })?,
        },
    };

    Ok(Some(ChiArguments {
        input_path,
        target_name,
        action,
    }))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ActionKind {
    Admit,
    CompilePsi,
    CompileNative,
    CompileProvider,
}
