import Std

namespace Paper14

/-!
The elementary finite core of Paper 14.

`binomial` is the Pascal recursion, `factorialTail` records the factors
introduced by moving from `n!` to `(n + k)!`, and `prefixCell` is the exact
half-open integer cell for a fixed leading word and suffix length.

The analytic row counts, discrepancy estimates, and factorial-scale
equidistribution arguments remain outside this module.
-/

/-- The factorial function used by the finite factorial identities. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

@[simp] theorem factorial_zero : factorial 0 = 1 := by
  rfl

@[simp] theorem factorial_succ (n : Nat) :
    factorial (n + 1) = (n + 1) * factorial n := by
  rfl

/-- The product of the `k` factors after `n` in `(n + k)!`. -/
def factorialTail : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => (n + k + 1) * factorialTail n k

@[simp] theorem factorialTail_zero (n : Nat) : factorialTail n 0 = 1 := by
  rfl

@[simp] theorem factorialTail_succ (n k : Nat) :
    factorialTail n (k + 1) = (n + k + 1) * factorialTail n k := by
  rfl

theorem factorial_succ_right (n : Nat) :
    factorial (n + 1) = factorial n * (n + 1) := by
  rw [factorial_succ]
  ac_rfl

/-- Splitting a factorial after `n` exposes the successive factors. -/
theorem factorial_add_eq_mul_tail (n k : Nat) :
    factorial (n + k) = factorial n * factorialTail n k := by
  induction k with
  | zero =>
      simp [factorialTail]
  | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega, factorial_succ, ih]
      simp only [factorialTail]
      ac_rfl

/-- Pascal's triangle, defined by its boundary values and recurrence. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomial n k + binomial n (k + 1)

@[simp] theorem binomial_zero_succ (k : Nat) :
    binomial 0 (k + 1) = 0 := by
  rfl

@[simp] theorem binomial_succ_zero (n : Nat) :
    binomial (n + 1) 0 = 1 := by
  rfl

@[simp] theorem binomial_zero_right (n : Nat) : binomial n 0 = 1 := by
  cases n <;> rfl

theorem pascal_recurrence (n k : Nat) :
    binomial (n + 1) (k + 1) = binomial n k + binomial n (k + 1) := by
  rfl

/-- A binomial coefficient above the diagonal is zero. -/
theorem binomial_eq_zero_of_lt {n k : Nat} (h : n < k) :
    binomial n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k => rfl
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [pascal_recurrence]
          have h₁ : n < k := by omega
          have h₂ : n < k + 1 := by omega
          rw [ih h₁, ih h₂]

@[simp] theorem binomial_self : ∀ n, binomial n n = 1
  | 0 => by
      rfl
  | n + 1 => by
      rw [pascal_recurrence, binomial_self]
      rw [binomial_eq_zero_of_lt (by omega)]

theorem binomial_one : ∀ n, binomial n 1 = n
  | 0 => by
      rfl
  | n + 1 => by
      rw [pascal_recurrence, binomial_one, binomial_zero_right]
      simp [Nat.add_comm]

/-- The Pascal recursion is symmetric across the center of each row. -/
theorem binomial_symm {n k : Nat} (hkn : k ≤ n) :
    binomial n k = binomial n (n - k) := by
  induction n generalizing k with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      rfl
  | succ n ih =>
      cases k with
      | zero =>
          rw [binomial_succ_zero, Nat.sub_zero]
          exact (binomial_self (n + 1)).symm
      | succ k =>
          by_cases hkeq : k = n
          · subst k
            rw [pascal_recurrence, binomial_self]
            rw [binomial_eq_zero_of_lt (by omega)]
            simp
          · have hklt : k < n := by omega
            rw [pascal_recurrence]
            have hright : n + 1 - (k + 1) = n - k := by omega
            rw [hright]
            have hsplit : n - k = (n - (k + 1)) + 1 := by omega
            rw [hsplit, pascal_recurrence]
            have hsym_k : binomial n k = binomial n (n - k) := ih (by omega)
            have hsym_succ : binomial n (k + 1) = binomial n (n - (k + 1)) :=
              ih (by omega)
            calc
              binomial n k + binomial n (k + 1) =
                  binomial n (n - k) + binomial n (n - (k + 1)) := by
                    rw [hsym_k, hsym_succ]
              _ = binomial n (n - (k + 1)) +
                    binomial n (n - (k + 1) + 1) := by
                rw [hsplit]
                exact Nat.add_comm _ _

/-- The half-open integer cell for a word `head` and a suffix of fixed length. -/
def prefixCell (base head value suffix : Nat) : Prop :=
  head * base ^ suffix ≤ value ∧ value < (head + 1) * base ^ suffix

instance prefixCellDecidable (base head value suffix : Nat) :
    Decidable (prefixCell base head value suffix) := by
  unfold prefixCell
  infer_instance

/-- A Pascal entry together with a concrete leading-word cell certificate. -/
def binomialPrefixCell (base n k head suffix : Nat) : Prop :=
  prefixCell base head (binomial n k) suffix

instance binomialPrefixCellDecidable (base n k head suffix : Nat) :
    Decidable (binomialPrefixCell base n k head suffix) := by
  unfold binomialPrefixCell
  infer_instance

theorem prefixCell_lower_endpoint (base head suffix : Nat) (hbase : 0 < base) :
    prefixCell base head (head * base ^ suffix) suffix := by
  unfold prefixCell
  constructor
  · exact Nat.le_refl _
  · have h := Nat.lt_succ_self head
    exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hbase)

theorem not_prefixCell_upper_endpoint (base head suffix : Nat) :
    ¬ prefixCell base head ((head + 1) * base ^ suffix) suffix := by
  unfold prefixCell
  omega

/-- Symmetric Pascal entries share every exact prefix cell. -/
theorem binomialPrefixCell_symm {base n k head suffix : Nat} (hkn : k ≤ n)
    (hcell : binomialPrefixCell base n k head suffix) :
    binomialPrefixCell base n (n - k) head suffix := by
  unfold binomialPrefixCell at hcell ⊢
  unfold prefixCell at hcell ⊢
  rw [binomial_symm hkn] at hcell
  exact hcell

end Paper14
