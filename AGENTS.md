# Repository instructions

## Lean and Mathlib setup

- The optional `lean-mathlib/` project is cache-first. In a fresh worktree, run
  `lake exe cache get` from `lean-mathlib/` before `lake build`.
- Before building, verify that
  `lean-mathlib/.lake/packages/mathlib/.lake/build/lib` contains roughly 6,400
  `.olean` files for the pinned Mathlib revision.
- If the cache is unavailable, copy the `.lake/packages` directory from a
  sibling worktree using the same Lean and Mathlib revisions. Ask the user
  before falling back to compiling Mathlib from source.
- Limit Lean builds with `LEAN_NUM_THREADS=8 nice -n 10 lake build` or
  `lake build -j8`, and avoid concurrent Lean builds on the same machine.
- Include these Mathlib setup constraints in every delegate brief that may
  touch `lean-mathlib/`.
