import Paper12.Digits

/-!
# Digit products and prefix cells

This module records the finite, exact part of the digit-product problem.  The
analytic estimates for varying multipliers are deliberately outside this
namespace.  `Paper12.Digits` supplies the radix representation and the generic
integer cell theorem; the definitions below attach the two digit-product
conventions to that theorem.
-/

namespace DigitProduct

open Paper12

/-- The ordinary product of the entries of a word. -/
def ordinaryProduct : List Nat → Nat
  | [] => 1
  | d :: ds => d * ordinaryProduct ds

/-- The product in which a zero digit has weight one. -/
def nonzeroProduct : List Nat → Nat
  | [] => 1
  | d :: ds => (if d = 0 then 1 else d) * nonzeroProduct ds

/-- A word is an ordinary-product input when it is a valid radix word with no
zero digit. -/
def ZeroFree (b : Nat) (ds : List Nat) : Prop :=
  Valid b ds ∧ ∀ d ∈ ds, 0 < d

theorem prefix_cell_iff {b a n : Nat} (hb : 2 ≤ b) (ha : 0 < a) :
    digitsBase b a <+: digitsBase b n ↔
      ∃ k, a * b^k ≤ n ∧ n < (a + 1) * b^k :=
  digits_prefix_iff hb ha

theorem ordinaryProduct_pos {ds : List Nat} (h : ∀ d ∈ ds, 0 < d) :
    0 < ordinaryProduct ds := by
  induction ds with
  | nil => simp [ordinaryProduct]
  | cons d ds ih =>
    have hd : 0 < d := h d (by simp)
    have hds : ∀ a ∈ ds, 0 < a := by
      intro a ha
      exact h a (by simp [ha])
    simp only [ordinaryProduct]
    exact Nat.mul_pos hd (ih hds)

theorem ordinaryProduct_digits_pos {b n : Nat}
    (h : ZeroFree b (digitsBase b n)) :
    0 < ordinaryProduct (digitsBase b n) :=
  ordinaryProduct_pos h.2

theorem ordinary_product_prefix_iff {b n : Nat}
    (hb : 2 ≤ b) (h : ZeroFree b (digitsBase b n)) :
    digitsBase b (ordinaryProduct (digitsBase b n)) <+: digitsBase b n ↔
      ∃ k, ordinaryProduct (digitsBase b n) * b^k ≤ n ∧
        n < (ordinaryProduct (digitsBase b n) + 1) * b^k := by
  exact digits_prefix_iff hb (ordinaryProduct_digits_pos h)

theorem decimal_product_prefix_iff {n : Nat}
    (h : ZeroFree 10 (digitsBase 10 n)) :
    digitsBase 10 (ordinaryProduct (digitsBase 10 n)) <+: digitsBase 10 n ↔
      ∃ k, ordinaryProduct (digitsBase 10 n) * 10^k ≤ n ∧
        n < (ordinaryProduct (digitsBase 10 n) + 1) * 10^k := by
  exact ordinary_product_prefix_iff (by decide) h

theorem binary_nonzero_product_eq_one_of_valid {ds : List Nat}
    (h : Valid 2 ds) : nonzeroProduct ds = 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : d < 2 := h d (by simp)
    have hds : Valid 2 ds := by
      intro a ha
      exact h a (by simp [ha])
    have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl <;> simp [nonzeroProduct, ih hds]

theorem binary_nonzero_product_eq_one {n : Nat} :
    nonzeroProduct (digitsBase 2 n) = 1 := by
  exact binary_nonzero_product_eq_one_of_valid (digits_valid (by decide) n)

/-- Every positive binary word begins with the one-digit word `[1]`. -/
theorem binary_nonzero_product_prefix {n : Nat} (hn : 0 < n) :
    digitsBase 2 (nonzeroProduct (digitsBase 2 n)) <+: digitsBase 2 n := by
  rw [binary_nonzero_product_eq_one]
  obtain ⟨d, ds, hd, hpos⟩ := digits_head (by decide : 2 ≤ 2) hn
  have hv := digits_valid (by decide : 2 ≤ 2) n
  rw [hd] at hv
  have hdlt : d < 2 := hv d (by simp)
  have hdone : d = 1 := by omega
  rw [hd, hdone]
  simp [digitsBase]

theorem binary_nonzero_product_cell {n : Nat} (hn : 0 < n) :
    ∃ k, (2^k ≤ n ∧ n < 2^(k+1)) ∧
      ∀ l, (2^l ≤ n ∧ n < 2^(l+1)) → l = k := by
  have hprefix : digitsBase 2 1 <+: digitsBase 2 n := by
    simpa [binary_nonzero_product_eq_one] using binary_nonzero_product_prefix hn
  obtain ⟨k, hk, hu⟩ := digits_prefix_cell_exists_unique
    (b := 2) (a := 1) (n := n) (by decide) (by decide)
    hprefix
  refine ⟨k, ?_, ?_⟩
  · simpa [Nat.pow_succ, Nat.mul_comm] using hk
  · intro l hl
    apply hu l
    simpa [Nat.pow_succ, Nat.mul_comm] using hl

theorem decimal_product_cell_unique {n : Nat}
    (hzero : ZeroFree 10 (digitsBase 10 n))
    (hhit : digitsBase 10 (ordinaryProduct (digitsBase 10 n)) <+:
      digitsBase 10 n) :
    ∃ k, (ordinaryProduct (digitsBase 10 n) * 10^k ≤ n ∧
      n < (ordinaryProduct (digitsBase 10 n) + 1) * 10^k) ∧
      ∀ l, (ordinaryProduct (digitsBase 10 n) * 10^l ≤ n ∧
        n < (ordinaryProduct (digitsBase 10 n) + 1) * 10^l) → l = k := by
  obtain ⟨k, hk, hu⟩ := digits_prefix_cell_exists_unique
    (b := 10) (a := ordinaryProduct (digitsBase 10 n)) (n := n)
    (by decide) (ordinaryProduct_digits_pos hzero) hhit
  exact ⟨k, hk, hu⟩

end DigitProduct
