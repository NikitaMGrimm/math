import Std

namespace Paper12

/-- Most significant digit first. Zero is [0]; bases zero and one are unsupported. -/
def digitsBase (b n : Nat) : List Nat :=
  if _hb : 2 ≤ b then
    if _hn : n < b then [n] else digitsBase b (n / b) ++ [n % b]
  else []
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- The positive part of OEIS A181929. -/
def IsA181929 (n : Nat) : Prop :=
  1 ≤ n ∧ digitsBase 10 n <+: digitsBase 2 n

def IsA341282 (k : Nat) : Prop :=
  1 ≤ k ∧ ∀ n, 10^(k-1) ≤ n → n < 10^k → ¬ IsA181929 n

/-- Choose the least missing length strictly above k; zero if it does not exist.
The enumeration theorem proves that the first branch always applies. -/
noncomputable def nextMissing (k : Nat) : Nat := by
  classical
  exact if h : ∃ j, k < j ∧ IsA341282 j ∧
      ∀ t, k < t → IsA341282 t → j ≤ t then Classical.choose h else 0

/-- One-based enumeration, with the auxiliary value zero at index zero. -/
noncomputable def a341282 : Nat → Nat
  | 0 => 0
  | i+1 => nextMissing (a341282 i)

noncomputable def a342363 (i : Nat) : Nat := a341282 (i+1) - a341282 i

/-- Number of missing decimal lengths in {1,...,N}. -/
noncomputable def count : Nat → Nat
  | 0 => 0
  | n+1 => count n + (by classical exact if IsA341282 (n+1) then 1 else 0)

end Paper12
