# Repository instructions

## Lean and Mathlib setup

- The optional `lean-mathlib/` project is cache-first. In a fresh worktree, run
  `lake exe cache get` from `lean-mathlib/` before building it.
- Before building, verify that the pinned Mathlib cache is present. If it is
  unavailable, copy the package build from a sibling worktree with the same
  revisions. Compiling Mathlib from source requires explicit approval.
- Run Lean builds through `scripts/lake-build`. The wrapper serializes builds
  that share the machine, derives a host-aware thread limit from available
  CPU and memory, and accepts a positive `LEAN_NUM_THREADS` override.
