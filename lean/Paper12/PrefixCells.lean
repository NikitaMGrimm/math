import Paper12.Digits

namespace Paper12

/-!
# Exact integer prefix cells

The interval characterization in `Digits` is convenient for proofs about
prefixes.  This file records two equivalent forms that are useful for finite
enumeration and for floored rational outputs: a cell is a translated finite
remainder interval, and division by a positive denominator can be moved into
the cell inequalities.
-/

/-- The floor of a nonnegative rational number represented by natural data. -/
def floorDiv (p q : Nat) : Nat := p / q

/-- A quotient is in its exact integer floor cell. -/
theorem floorDiv_eq_iff {p q k : Nat} (hq : 0 < q) :
    floorDiv p q = k ↔ k * q ≤ p ∧ p < (k + 1) * q := by
  unfold floorDiv
  constructor
  · intro h
    have hlo : k ≤ p / q := by omega
    have hhi : p / q < k + 1 := by omega
    exact ⟨(Nat.le_div_iff_mul_le hq).mp hlo,
      (Nat.div_lt_iff_lt_mul hq).mp hhi⟩
  · exact fun h => Nat.div_eq_of_lt_le h.1 h.2

/-- Every integer prefix cell is a translate of the remainder interval
    `0 ≤ r < b^k`. -/
theorem prefix_cell_remainder_iff {b a n k : Nat} :
    a * b^k ≤ n ∧ n < (a + 1) * b^k ↔
      ∃ r, r < b^k ∧ n = a * b^k + r := by
  constructor
  · rintro ⟨hlo, hhi⟩
    rw [Nat.add_comm, Nat.add_mul, Nat.one_mul] at hhi
    have hr : n - a * b^k < b^k := by omega
    refine ⟨n - a * b^k, hr, ?_⟩
    simpa [Nat.add_comm] using (Nat.sub_add_cancel hlo).symm
  · rintro ⟨r, hr, rfl⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- A positive base-(b) prefix is exactly a prefix followed by a bounded
    remainder at a unique suffix length. -/
theorem digits_prefix_remainder_iff {b a n : Nat} (hb : 2 ≤ b) (ha : 0 < a) :
    digitsBase b a <+: digitsBase b n ↔
      ∃ k r, r < b^k ∧ n = a * b^k + r := by
  rw [digits_prefix_iff hb ha]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨r, hr, hn⟩ := (prefix_cell_remainder_iff (b := b) (a := a) (n := n) (k := k)).mp hk
    exact ⟨k, r, hr, hn⟩
  · rintro ⟨k, r, hr, hn⟩
    exact ⟨k, (prefix_cell_remainder_iff (b := b) (a := a) (n := n) (k := k)).mpr
      ⟨r, hr, hn⟩⟩

/-- A floored rational output has a positive base-(b) prefix exactly when
    its numerator lies in the corresponding denominator-scaled cell. -/
theorem digits_prefix_floor_iff {b a p q : Nat} (hb : 2 ≤ b) (ha : 0 < a) (hq : 0 < q) :
    digitsBase b a <+: digitsBase b (floorDiv p q) ↔
      ∃ k, a * b^k * q ≤ p ∧ p < (a + 1) * b^k * q := by
  unfold floorDiv
  rw [digits_prefix_iff hb ha]
  constructor
  · rintro ⟨k, hlo, hhi⟩
    exact ⟨k, (Nat.le_div_iff_mul_le hq).mp hlo,
      (Nat.div_lt_iff_lt_mul hq).mp hhi⟩
  · rintro ⟨k, hlo, hhi⟩
    exact ⟨k, (Nat.le_div_iff_mul_le hq).mpr hlo,
      (Nat.div_lt_iff_lt_mul hq).mpr hhi⟩

/-- Floored rational prefix cells have at most one suffix length. -/
theorem prefix_floor_cell_unique {b a p q k l : Nat} (hb : 2 ≤ b) (ha : 0 < a)
    (hq : 0 < q) (hk : a * b^k * q ≤ p ∧ p < (a + 1) * b^k * q)
    (hl : a * b^l * q ≤ p ∧ p < (a + 1) * b^l * q) :
    k = l := by
  apply prefix_cell_unique hb ha
  · exact ⟨(Nat.le_div_iff_mul_le hq).mpr hk.1,
      (Nat.div_lt_iff_lt_mul hq).mpr hk.2⟩
  · exact ⟨(Nat.le_div_iff_mul_le hq).mpr hl.1,
      (Nat.div_lt_iff_lt_mul hq).mpr hl.2⟩

/-- A floored rational prefix determines one cell and therefore one suffix
    length. -/
theorem digits_prefix_floor_cell_exists_unique {b a p q : Nat} (hb : 2 ≤ b)
    (ha : 0 < a) (hq : 0 < q)
    (hprefix : digitsBase b a <+: digitsBase b (floorDiv p q)) :
    ∃ k, (a * b^k * q ≤ p ∧ p < (a + 1) * b^k * q) ∧
      ∀ l, (a * b^l * q ≤ p ∧ p < (a + 1) * b^l * q) → l = k := by
  obtain ⟨k, hk⟩ := (digits_prefix_floor_iff hb ha hq).mp hprefix
  refine ⟨k, hk, ?_⟩
  intro l hl
  exact (prefix_floor_cell_unique hb ha hq hk hl).symm

example : floorDiv 1234 10 = 123 := by decide

example : digitsBase 10 12 <+: digitsBase 10 (floorDiv 1234 10) := by
  simp [floorDiv, digitsBase]

example : ¬ digitsBase 10 13 <+: digitsBase 10 (floorDiv 1234 10) := by
  simp [floorDiv, digitsBase]

end Paper12
