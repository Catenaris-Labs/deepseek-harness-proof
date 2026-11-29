#!/bin/sh
# Initialize the verified harness and keep its worktree-local hook installer usable.
set -eu
cd "$(dirname "$0")/../.."
git submodule update --init -- upstream
cd upstream

# Git places core.worktree in the shared config of a freshly cloned submodule.
# The harness postinstall expects it in the main worktree's config instead.
if worktree=$(git config --local --get core.worktree); then
  gitdir=$(git rev-parse --absolute-git-dir)
  common=$(git rev-parse --path-format=absolute --git-common-dir)
  [ "$gitdir" = "$common" ] || { echo "Initialize from the main harness worktree" >&2; exit 1; }
  if [ "$(git config --local --bool --get extensions.worktreeConfig || true)" != true ]; then
    for cfg in "$common/config.worktree" "$common"/worktrees/*/config.worktree; do
      [ ! -s "$cfg" ] || { echo "Inspect existing dormant worktree settings in $cfg first" >&2; exit 1; }
    done
    git config --local core.repositoryFormatVersion 1
    git config --local extensions.worktreeConfig true
  fi
  git config --worktree core.worktree "$worktree"
  git config --local --unset core.worktree
fi
