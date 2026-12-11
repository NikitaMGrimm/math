import Paper12.PrefixCells
import CrossBase.IntegerCells

namespace SelfPrefixSevenBases

open Paper12
open CrossBase

/-!
# Elementary prefix cells for Paper 1

The asymptotic arguments in Paper 1 are outside this zero-dependency
workspace.  This module records the exact natural-number layer used by the
prefix tests.  It defines the binomial counts needed for the central and
nonnegative-shifted examples, then transfers the generic `Paper12` cell
criterion to those counts.
-/

/-- Pascal's binomial coefficient, defined using only natural-number recursion. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomial n k + binomial n (k + 1)

theorem binomial_succ_succ (n k : Nat) :
    binomial (n + 1) (k + 1) = binomial n k + binomial n (k + 1) := by
  rfl

theorem binomial_pos_of_le : ∀ {n k : Nat}, k ≤ n → 0 < binomial n k := by
  intro n
  induction n with
  | zero =>
      intro k hk
      have : k = 0 := by omega
      subst k
      simp [binomial]
  | succ n ih =>
      intro k hk
      cases k with
      | zero => simp [binomial]
      | succ k =>
          rw [binomial]
          have hkn : k ≤ n := by omega
          exact Nat.add_pos_left (ih hkn) _

theorem binomial_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binomial n k = 0 := by
  intro n
  induction n with
  | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k => simp [binomial]
  | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
          rw [binomial]
          have hnk : n < k := by omega
          have hnk' : n < k + 1 := by omega
          rw [ih hnk, ih hnk']

theorem binomial_succ_one (n : Nat) : binomial (n + 1) 1 = n + 1 := by
  induction n with
  | zero => simp [binomial]
  | succ n ih =>
      change binomial (n + 1) 0 + binomial (n + 1) 1 = n + 2
      rw [ih]
      simp [binomial]
      omega

/-- The central binomial count from the first combinatorial application. -/
def centralBinomial (n : Nat) : Nat := binomial (2 * n) n

/-- A nonnegative version of the shifted binomial count in Paper 1. -/
def shiftedBinomial (s t n : Nat) : Nat := binomial (2 * n + s) (n + t)

theorem centralBinomial_pos (n : Nat) : 0 < centralBinomial n := by
  unfold centralBinomial
  apply binomial_pos_of_le
  omega

theorem shiftedBinomial_pos {s t n : Nat} (ht : t ≤ n) :
    0 < shiftedBinomial s t n := by
  unfold shiftedBinomial
  apply binomial_pos_of_le
  omega

/-- The exact prefix condition for a central binomial value. -/
def centralPrefix (b n : Nat) : Prop :=
  digitsBase b n <+: digitsBase b (centralBinomial n)

/-- The exact prefix condition for a nonnegative shifted binomial value. -/
def shiftedPrefix (b s t n : Nat) : Prop :=
  digitsBase b n <+: digitsBase b (shiftedBinomial s t n)

theorem central_prefix_iff_cell {b n : Nat} (hb : 2 ≤ b) (hn : 0 < n) :
    centralPrefix b n ↔ ∃ k, baseCell b n k (centralBinomial n) := by
  simpa [centralPrefix] using
    (prefix_cell_iff (a := b) (w := n) (n := centralBinomial n) hb hn)

theorem shifted_prefix_iff_cell {b s t n : Nat} (hb : 2 ≤ b) (hn : 0 < n) :
    shiftedPrefix b s t n ↔ ∃ k, baseCell b n k (shiftedBinomial s t n) := by
  simpa [shiftedPrefix] using
    (prefix_cell_iff (a := b) (w := n) (n := shiftedBinomial s t n) hb hn)

theorem central_prefix_iff_quotient {b n : Nat} (hb : 2 ≤ b) (hn : 0 < n) :
    centralPrefix b n ↔
      ∃ k, centralBinomial n / b^k = n := by
  rw [central_prefix_iff_cell hb hn]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, Nat.div_eq_of_lt_le hk.1 hk.2⟩
  · rintro ⟨k, hq⟩
    have hpow : 0 < b^k := Nat.pow_pos (by omega)
    have hlo : n ≤ centralBinomial n / b^k := by simp [hq]
    have hhi : centralBinomial n / b^k < n + 1 := by
      rw [hq]
      omega
    exact ⟨k, (Nat.le_div_iff_mul_le hpow).mp hlo,
      (Nat.div_lt_iff_lt_mul hpow).mp hhi⟩

theorem shifted_prefix_iff_quotient {b s t n : Nat} (hb : 2 ≤ b) (hn : 0 < n) :
    shiftedPrefix b s t n ↔
      ∃ k, shiftedBinomial s t n / b^k = n := by
  rw [shifted_prefix_iff_cell hb hn]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, Nat.div_eq_of_lt_le hk.1 hk.2⟩
  · rintro ⟨k, hq⟩
    have hpow : 0 < b^k := Nat.pow_pos (by omega)
    have hlo : n ≤ shiftedBinomial s t n / b^k := by simp [hq]
    have hhi : shiftedBinomial s t n / b^k < n + 1 := by
      rw [hq]
      omega
    exact ⟨k, (Nat.le_div_iff_mul_le hpow).mp hlo,
      (Nat.div_lt_iff_lt_mul hpow).mp hhi⟩

/-- The seven numeral radices listed in the Paper 1 classification. -/
def paperRadices : List Nat := [2, 3, 4, 8, 9, 16, 32]

theorem paper_radices_nodup : paperRadices.Nodup := by
  decide

theorem paper_radices_mem (b : Nat) :
    b ∈ paperRadices ↔ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 8 ∨
      b = 9 ∨ b = 16 ∨ b = 32 := by
  simp [paperRadices, or_assoc, or_left_comm, or_comm]

theorem central_binomial_four : centralBinomial 4 = 70 := by
  decide

theorem central_binomial_seventeen : centralBinomial 17 = 2333606220 := by
  decide

/-- The finite binary certificate (B_4=70) from Paper 1. -/
theorem central_binary_certificate :
    centralPrefix 2 4 ∧ baseCell 2 4 4 (centralBinomial 4) := by
  constructor
  · exact (central_prefix_iff_cell (b := 2) (n := 4) (by decide) (by decide)).mpr
      ⟨4, by decide, by decide⟩
  · simp [baseCell, centralBinomial, binomial]

/-- The second finite binary cell quoted in the Paper 1 discussion. -/
theorem central_binary_seventeen_certificate :
    baseCell 2 17 27 (centralBinomial 17) := by
  simp [baseCell, centralBinomial, binomial]

end SelfPrefixSevenBases
