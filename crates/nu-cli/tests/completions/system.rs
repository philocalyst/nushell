//! Completions of what the system holds: the keywords that group commands, the processes, the
//! users and groups, and the environment.

use super::support::{merge_input, new_program_engine};
use nu_cli::NuCompleter;
use reedline::Suggestion;
use std::sync::Arc;

/// The suggestions for `line`, over an engine that has run `setup`. Its working directory holds
/// `notes.txt` and `docs/`, and `PATH` holds `git`.
fn complete(setup: &str, line: &str) -> Arc<[Suggestion]> {
    let (_root, mut engine_state, mut stack) = new_program_engine(&["git"]);
    merge_input(setup.as_bytes(), &mut engine_state, &mut stack).expect("setup runs");
    engine_state
        .merge_env(&mut stack)
        .expect("setup environment");
    NuCompleter::new(Arc::new(engine_state), Arc::new(stack)).complete_blocking(line, line.len())
}

fn values(suggestions: &[Suggestion]) -> Vec<&str> {
    suggestions.iter().map(|s| s.value.as_str()).collect()
}

/// Whether any suggestion is the name of the fixture's files.
fn offers_files(suggestions: &[Suggestion]) -> bool {
    suggestions
        .iter()
        .any(|s| s.value == "notes.txt" || s.value == "docs/")
}

#[test]
fn the_subcommands_of_export_complete_like_any_command() {
    let found = complete("", "export d");
    assert!(
        values(&found).contains(&"export def"),
        "{:?}",
        values(&found)
    );
    assert!(!offers_files(&found));

    let found = complete("", "export ");
    for kind in ["def", "alias", "const", "extern", "module", "use"] {
        let name = format!("export {kind}");
        assert!(values(&found).contains(&name.as_str()), "{name}");
    }
    // Each replaces what was typed, `export ` included.
    assert!(found.iter().all(|s| (s.span.start, s.span.end) == (0, 7)));

    assert!(complete("", "export zzz").is_empty());
}

/// The process running the test is found by the start of its name, and what is inserted is its
/// id.
#[test]
fn kill_finds_a_process_by_its_name() {
    let exe = std::env::current_exe().expect("the test's executable");
    let name = exe
        .file_name()
        .and_then(|name| name.to_str())
        .expect("a name");
    // A kernel keeps 15 characters of a name.
    let typed: String = name.chars().take(12).collect();

    let found = complete("", &format!("kill {typed}"));
    let pid = std::process::id().to_string();
    let ours = found
        .iter()
        .find(|s| s.value == pid)
        .unwrap_or_else(|| panic!("{pid} not among {:?}", values(&found)));
    assert!(ours.display_value().contains(&typed), "{ours:?}");
    assert!(!offers_files(&found));

    // Its id finds it too.
    let found = complete("", &format!("kill {pid}"));
    assert!(values(&found).contains(&pid.as_str()));
}

/// The current user as the account database names them, and their primary group.
#[cfg(unix)]
fn me() -> Option<(String, String)> {
    let user = nix::unistd::User::from_uid(nix::unistd::Uid::current()).ok()??;
    let group = nix::unistd::Group::from_gid(user.gid).ok()??;
    Some((user.name, group.name))
}

#[cfg(unix)]
#[test]
fn the_user_of_sudo_is_a_user_and_never_a_file() {
    let Some((me, _)) = me() else { return };

    for line in ["sudo -u ", "sudo -Eu ", "sudo --user ", "doas -u "] {
        let found = complete("", line);
        assert_eq!(values(&found).first(), Some(&me.as_str()), "{line:?}");
        assert!(!offers_files(&found), "{line:?}");
    }
    // The wrapped command, after the user, is not the user's.
    assert!(!values(&complete("", "sudo -u root ")).contains(&me.as_str()));
}

/// An option whose value cannot be listed has no value to offer, and certainly no files.
#[test]
fn the_value_of_a_wrapper_option_is_not_a_file() {
    for line in ["sudo -C ", "nice -n ", "timeout -k ", "env -S "] {
        assert!(complete("", line).is_empty(), "{line:?}");
    }
    // `timeout -s` lists POSIX signals, never files.
    let signals = complete("", "timeout -s ");
    assert!(values(&signals).contains(&"TERM"));
    assert!(!offers_files(&signals));
    // Options whose values are paths still complete them.
    assert!(offers_files(&complete("", "time -o ")));
}

#[test]
fn env_offers_the_variables_to_assign() {
    let found = complete("$env.SYSTEM_TEST_VAR = 1", "env SYSTEM_");
    assert_eq!(values(&found), ["SYSTEM_TEST_VAR="]);
    // The value is typed next, so no space follows.
    assert!(!found[0].append_whitespace);

    let found = complete("$env.SYSTEM_TEST_VAR = 1", "env ");
    assert!(values(&found).contains(&"SYSTEM_TEST_VAR="));
    assert!(!offers_files(&found));
}

#[cfg(unix)]
#[test]
fn the_group_of_an_owner_follows_the_colon() {
    let Some((user, group)) = me() else { return };
    let setup = "def 'nu-complete owner' [] { {builtin: owner} }\n\
                 extern chown [owner: string@'nu-complete owner', ...files: path]";

    let line = format!("chown {user}:");
    let found = complete(setup, &line);
    assert!(
        values(&found).contains(&group.as_str()),
        "{:?}",
        values(&found)
    );
    assert!(!offers_files(&found));
    // Only what follows the colon is replaced.
    assert!(found.iter().all(|s| s.span.start == line.len()));

    let found = complete(setup, "chown ");
    assert_eq!(values(&found).first(), Some(&user.as_str()));
}

/// The member of `$env` named `name` that the end of `line` is completed to.
fn env_member(line: &str, name: &str) -> nu_cli::SemanticSuggestion {
    let (_root, engine_state, mut stack) = new_program_engine(&[]);
    // As the config files leave it.
    let config = nu_protocol::IntoValue::into_value(
        engine_state.get_config().as_ref().clone(),
        nu_protocol::Span::unknown(),
    );
    stack.add_env_var("config".into(), config);
    let found =
        nu_cli::CompletionEngine::new(&engine_state, &stack).fetch_completions_at(line, line.len());
    (found.into_iter())
        .find(|found| found.suggestion.value == name)
        .unwrap_or_else(|| panic!("{name} is offered for {line}"))
}

#[test]
fn a_setting_previews_its_documentation_and_the_code_that_sets_it() {
    let quick = env_member("$env.config.completions.qu", "quick");
    let description = quick.suggestion.description.unwrap_or_default();
    assert!(
        description.contains("Controls auto-selection"),
        "{description}"
    );
    let Some(nu_protocol::Value::String { val: preview, .. }) = quick.preview else {
        panic!("a preview of text: {:?}", quick.preview);
    };
    assert!(preview.contains("Default: true"), "{preview}");
    assert!(
        preview.contains("$env.config.completions.quick = true"),
        "{preview}"
    );
}

#[test]
fn a_record_of_settings_is_described_and_previewed_by_the_settings_in_it() {
    let errors = env_member("$env.config.display_e", "display_errors");
    assert_eq!(
        errors.suggestion.description.as_deref(),
        Some("record · exit_code, termination_signal")
    );
    let Some(nu_protocol::Value::Record { val: fields, .. }) = errors.preview else {
        panic!("a preview of the settings: {:?}", errors.preview);
    };
    let first = fields.get("exit_code").and_then(|line| line.as_str().ok());
    assert!(first.is_some_and(|line| !line.is_empty()), "{fields:?}");
}
