import Paper12.PrefixCells

namespace Paper9

open Paper12

/-!
# Factorials, bounded partitions, and exact prefix cells

This file contains the elementary Nat-valued layer used by the factorial and
partition-prefix paper.  The partition function is represented by the usual
bounded recurrence, while prefix hits are represented by half-open integer
cells.  No asymptotic, real-analytic, or measure-theoretic statement is used.
-/

/-- The factorial sequence, defined by its elementary recurrence. -/
def factorialSeq : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorialSeq n

theorem factorialSeq_zero : factorialSeq 0 = 1 := by
  simp [factorialSeq]

theorem factorialSeq_succ (n : Nat) :
    factorialSeq (n + 1) = (n + 1) * factorialSeq n := by
  simp [factorialSeq]

theorem factorialSeq_pos (n : Nat) : 0 < factorialSeq n := by
  induction n with
  | zero => simp [factorialSeq]
  | succ n ih =>
      simp [factorialSeq, ih]

/-- The number of partitions of `n` whose parts are at most `k`.

The second argument is a finite bound.  When the bound is increased by one,
partitions either omit that part size or use it at least once.  The latter
case removes one part and leaves the same bound.
-/
def partitionsAtMost : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 0
  | n + 1, k + 1 =>
      partitionsAtMost (n + 1) k +
        if k + 1 ≤ n + 1 then
          partitionsAtMost ((n + 1) - (k + 1)) (k + 1)
        else 0
termination_by n k => n + k
decreasing_by
  · omega
  · omega

/-- The ordinary finite partition values obtained by allowing parts up to `n`. -/
def partitionNumber (n : Nat) : Nat := partitionsAtMost n n

theorem partitionsAtMost_zero (k : Nat) : partitionsAtMost 0 k = 1 := by
  simp [partitionsAtMost]

theorem partitionsAtMost_zero_bound (n : Nat) : partitionsAtMost (n + 1) 0 = 0 := by
  simp [partitionsAtMost]

/-- The bounded partition recurrence, with the no-room branch explicit. -/
theorem partitionsAtMost_recurrence (n k : Nat) :
    partitionsAtMost (n + 1) (k + 1) =
      partitionsAtMost (n + 1) k +
        if k + 1 ≤ n + 1 then
          partitionsAtMost ((n + 1) - (k + 1)) (k + 1)
        else 0 := by
  simp [partitionsAtMost]

/-- The half-open integer cell for a positive base-`b` prefix. -/
def integerPrefixCell (b a n k : Nat) : Prop :=
  a * b^k ≤ n ∧ n < (a + 1) * b^k

/-- A prefix is hit exactly when the value lies in one integer cell. -/
theorem digits_prefix_iff_integerPrefixCell {b a n : Nat} (hb : 2 ≤ b)
    (ha : 0 < a) :
    digitsBase b a <+: digitsBase b n ↔
      ∃ k, integerPrefixCell b a n k := by
  simpa [integerPrefixCell] using (digits_prefix_iff hb ha)

/-- The half-open cell for a floored rational output. -/
def floorPrefixCell (b a p q k : Nat) : Prop :=
  a * b^k * q ≤ p ∧ p < (a + 1) * b^k * q

/-- A floored rational prefix is hit exactly when its numerator lies in a
    denominator-scaled integer cell. -/
theorem digits_prefix_iff_floorPrefixCell {b a p q : Nat} (hb : 2 ≤ b)
    (ha : 0 < a) (hq : 0 < q) :
    digitsBase b a <+: digitsBase b (floorDiv p q) ↔
      ∃ k, floorPrefixCell b a p q k := by
  simpa [floorPrefixCell] using (digits_prefix_floor_iff hb ha hq)

/-- The quotient floor is characterized by its half-open integer cell. -/
theorem floorDiv_eq_iff_integerCell {p q k : Nat} (hq : 0 < q) :
    floorDiv p q = k ↔ k * q ≤ p ∧ p < (k + 1) * q := by
  exact floorDiv_eq_iff hq

/-- A factorial prefix hit is an exact cell for the factorial value. -/
def factorialPrefixHit (b n : Nat) : Prop :=
  ∃ k, integerPrefixCell b n (factorialSeq n) k

/-- The factorial prefix predicate agrees with the ordinary digit-prefix
    predicate. -/
theorem factorialPrefixHit_iff_digits {b n : Nat} (hb : 2 ≤ b)
    (hn : 0 < n) :
    factorialPrefixHit b n ↔
      digitsBase b n <+: digitsBase b (factorialSeq n) := by
  simpa [factorialPrefixHit] using
    (digits_prefix_iff_integerPrefixCell (b := b) (a := n)
      (n := factorialSeq n) hb hn).symm

end Paper9
