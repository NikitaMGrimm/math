import PrimePrefix

namespace PrimeRadical

open PrimePrefix

/-!
This module isolates the finite Nat-only part of Paper 17.

`primeFactors` is a bounded support list, so its membership theorem records
exact divisibility by a trial-division prime without invoking a factorization
library.  `radical` is the product of that support.  The squarefree theorem
and the prefix-cell theorem are the reusable statements used by the paper's
radical-prefix tests.  Prime-distribution estimates, smooth cofactors, and
real-valued asymptotics are outside this module.
-/

/-- The finite list of primes dividing `n`, bounded by `n` itself. -/
def primeFactors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun p => decide (Prime p ∧ p ∣ n))

/-- The product of a finite list, kept local to the zero-dependency project. -/
def listProduct : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProduct xs

/-- The radical obtained by multiplying the finite prime-factor support. -/
def radical (n : Nat) : Nat :=
  listProduct (primeFactors n)

/-- A Boolean finite-support squarefree test. -/
def squarefreeTest (n : Nat) : Bool :=
  (primeFactors n).all (fun p => decide (¬ p^2 ∣ n))

/-- `n` is squarefree when no supported prime occurs to the second power. -/
def Squarefree (n : Nat) : Prop :=
  squarefreeTest n = true

instance squarefreeDecidable (n : Nat) : Decidable (Squarefree n) := by
  unfold Squarefree
  infer_instance

/-- Membership in the finite support is exact divisibility by a trial prime. -/
theorem mem_primeFactors_iff {n p : Nat} :
    p ∈ primeFactors n ↔ p < n + 1 ∧ Prime p ∧ p ∣ n := by
  simp [primeFactors]

/-- For a positive integer the support bound is automatic. -/
theorem mem_primeFactors_iff_of_pos {n p : Nat} (hn : 0 < n) :
    p ∈ primeFactors n ↔ Prime p ∧ p ∣ n := by
  rw [mem_primeFactors_iff]
  constructor
  · intro h
    exact ⟨h.2.1, h.2.2⟩
  · rintro ⟨hp, hd⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), hp, hd⟩

/-- Every supported entry is prime. -/
theorem prime_of_mem_primeFactors {n p : Nat} (h : p ∈ primeFactors n) :
    Prime p :=
  (mem_primeFactors_iff.mp h).2.1

/-- Every supported entry divides the number. -/
theorem dvd_of_mem_primeFactors {n p : Nat} (h : p ∈ primeFactors n) :
    p ∣ n :=
  (mem_primeFactors_iff.mp h).2.2

/-- Every prime divisor of a positive number occurs in the finite support. -/
theorem mem_primeFactors_of_prime_dvd {n p : Nat} (hn : 0 < n)
    (hp : Prime p) (hd : p ∣ n) :
    p ∈ primeFactors n :=
  (mem_primeFactors_iff_of_pos hn).mpr ⟨hp, hd⟩

/-- The support contains no repeated prime. -/
theorem primeFactors_nodup (n : Nat) :
    (primeFactors n).Nodup := by
  exact List.Sublist.nodup List.filter_sublist List.nodup_range

private theorem listProduct_pos_of_all_prime {xs : List Nat}
    (h : ∀ p, p ∈ xs → Prime p) :
    0 < listProduct xs := by
  induction xs with
  | nil => simp [listProduct]
  | cons p xs ih =>
      have hp : Prime p := h p (by simp)
      have hxs : ∀ q, q ∈ xs → Prime q := by
        intro q hq
        exact h q (by simp [hq])
      have hprod := ih hxs
      simp only [listProduct]
      have hp2 := prime_ge_two hp
      exact Nat.mul_pos (by omega) hprod

/-- The radical is always positive, including the empty support case. -/
theorem radical_pos (n : Nat) :
    0 < radical n := by
  unfold radical
  apply listProduct_pos_of_all_prime
  intro p hp
  exact prime_of_mem_primeFactors hp

/-- The finite squarefree test is equivalent to its support predicate. -/
theorem squarefree_iff_support {n : Nat} :
    Squarefree n ↔ ∀ p, p ∈ primeFactors n → ¬ p^2 ∣ n := by
  unfold Squarefree squarefreeTest
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq]

/-- On positive inputs, the support test is the usual prime-square criterion. -/
theorem squarefree_iff_prime_square_not_dvd_of_pos {n : Nat} (hn : 0 < n) :
    Squarefree n ↔ ∀ p, Prime p → ¬ p^2 ∣ n := by
  rw [squarefree_iff_support]
  constructor
  · intro h p hp hsq
    have hp_dvd_pow : p ∣ p^2 := by
      refine ⟨p, ?_⟩
      simp [Nat.pow_two, Nat.mul_comm]
    have hmem : p ∈ primeFactors n :=
      mem_primeFactors_of_prime_dvd hn hp (Nat.dvd_trans hp_dvd_pow hsq)
    exact h p hmem hsq
  · intro h p hmem hsq
    exact h p (prime_of_mem_primeFactors hmem) hsq

/-- A strict radical prefix is the paper's half-open integer-cell condition. -/
def RadicalStrictPrefix (b n : Nat) : Prop :=
  ProperPrefix b (radical n) n

/-- A strict radical prefix has a positive suffix cell. -/
theorem radicalStrictPrefix_iff_cell {b n : Nat} (hb : 2 ≤ b) :
    RadicalStrictPrefix b n ↔
      ∃ k, 0 < k ∧ Cell b (radical n) n k := by
  unfold RadicalStrictPrefix
  exact properPrefix_iff_cell hb (radical_pos n)

/-- The same strict-prefix test exposes the appended integer remainder. -/
theorem radicalStrictPrefix_iff_append {b n : Nat} (hb : 2 ≤ b) :
    RadicalStrictPrefix b n ↔
      ∃ k r, 0 < k ∧ r < b^k ∧ n = b^k * radical n + r := by
  unfold RadicalStrictPrefix
  exact properPrefix_iff_append hb (radical_pos n)

end PrimeRadical
