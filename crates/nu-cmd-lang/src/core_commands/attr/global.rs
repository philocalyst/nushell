use nu_engine::command_prelude::*;

#[derive(Clone)]
pub struct AttrGlobal;

impl Command for AttrGlobal {
    fn name(&self) -> &str {
        "attr global"
    }

    fn signature(&self) -> Signature {
        Signature::build("attr global")
            .input_output_type(Type::Nothing, Type::Bool)
            .category(Category::Core)
    }

    fn description(&self) -> &str {
        "Attribute letting an extern's options also follow the words of its subcommands."
    }

    fn extra_description(&self) -> &str {
        "With `@global` on `extern kubectl [--namespace(-n): string]`, `kubectl get -n kube-system` reads `-n` as kubectl's, as kubectl, jj and nix do. A subcommand's own option of the same spelling wins."
    }

    fn run(
        &self,
        _engine_state: &EngineState,
        _stack: &mut Stack,
        call: &Call,
        _input: PipelineData,
    ) -> Result<PipelineData, ShellError> {
        Ok(Value::bool(true, call.head).into_pipeline_data())
    }

    fn run_const(
        &self,
        _working_set: &StateWorkingSet,
        _stack: &mut Stack,
        call: &Call,
        _input: PipelineData,
    ) -> Result<PipelineData, ShellError> {
        Ok(Value::bool(true, call.head).into_pipeline_data())
    }

    fn is_const(&self) -> bool {
        true
    }

    fn examples(&self) -> Vec<Example<'_>> {
        vec![Example {
            description: "Read `--namespace` after `kubectl get` too.",
            example: "@global\nextern kubectl [--namespace(-n): string]\nextern \"kubectl get\" [resource?: string]",
            result: None,
        }]
    }
}
