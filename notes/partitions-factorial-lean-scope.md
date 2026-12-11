# Paper 9 Lean scope

The zero-dependency Lean core in `lean/Paper9` records the Nat recurrence for
factorials, the bounded partition recurrence, and the half-open integer cells
for ordinary and floored-rational prefixes.  Lean-checked finite examples
cover the initial partition values and the decimal factorial prefix hits at
indices 1, 2, 198, and 217.

The formalization does not include partition or factorial asymptotics,
discrepancy estimates, multiplier limsup dimensions, mass transference, or
real analysis.
