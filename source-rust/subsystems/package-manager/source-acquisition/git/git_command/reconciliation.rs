// Error precedence rules when reconciling command outcomes with resolution
// budgets and cache custody checks (`GitCleanupFailed` outranks budget expiry;
// namespace and invalidation errors outrank operation results).

use crate::source_acquisition::SourceResolveError;

pub(crate) fn reconcile_git_command_result<T>(
    result: Result<T, SourceResolveError>,
    budget_result: Result<(), SourceResolveError>,
) -> Result<T, SourceResolveError> {
    match (result, budget_result) {
        (Err(error @ SourceResolveError::GitCleanupFailed { .. }), _) => Err(error),
        (_, Err(error)) => Err(error),
        (result, Ok(())) => result,
    }
}

pub(crate) fn reconcile_git_cache_operation_result<T>(
    operation_result: Result<T, SourceResolveError>,
    namespace_result: Result<(), SourceResolveError>,
    invalidation_result: Option<Result<(), SourceResolveError>>,
) -> Result<T, SourceResolveError> {
    namespace_result?;
    if let Some(Err(error)) = invalidation_result {
        return Err(error);
    }
    operation_result
}
