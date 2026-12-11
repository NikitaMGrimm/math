# Optional Mathlib workspace

This workspace is separate from the zero-dependency project in [../lean](../lean).
Its [Lake file](lakefile.toml) fetches Mathlib through Git and pins it to the
`v4.20.0` tag. The matching Lean toolchain is recorded in
[lean-toolchain](lean-toolchain).

From this directory, run the following with the repository's Lean 4.20.0
installation.

```sh
export ELAN_HOME=/home/nikita/.elan
export PATH="$ELAN_HOME/bin:$PATH"
lake update
lake build
```

[AnalysisExamples.lean](AnalysisExamples.lean) imports `Mathlib` and verifies a
real floor calculation and a logarithm identity. The existing project remains
independent and can be checked with `cd ../lean && lake build`.
