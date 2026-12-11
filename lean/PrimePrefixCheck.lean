import PrimePrefix

namespace PrimePrefix

/-! Focused executable checks for the exact prime-prefix identities. -/

example : Prime 2 := prime_two
example : Prime 3 := prime_three
example : ¬ Prime 4 := not_prime_four

theorem prime31 : Prime 31 := by
  change primeTest 31 = true
  decide

set_option maxRecDepth 10000 in
theorem prime313 : Prime 313 := by
  change primeTest 313 = true
  decide

example : PrimePrefix 10 3 31 := by
  apply (primePrefix_iff_append (b := 10) (u := 3) (v := 31) (by decide)).mpr
  exact ⟨prime_three, prime31, 1, 1, by decide, by decide, by decide⟩

example : PrimePrefix 10 31 313 := by
  apply (primePrefix_iff_append (b := 10) (u := 31) (v := 313) (by decide)).mpr
  exact ⟨prime31, prime313, 1, 3, by decide, by decide, by decide⟩

example : PrimePrefix 10 3 313 :=
  primePrefix_trans (b := 10) (u := 3) (v := 31) (w := 313)
    (by
      apply (primePrefix_iff_append (b := 10) (u := 3) (v := 31) (by decide)).mpr
      exact ⟨prime_three, by decide, 1, 1, by decide, by decide, by decide⟩)
    (by
      apply (primePrefix_iff_append (b := 10) (u := 31) (v := 313) (by decide)).mpr
      exact ⟨prime31, prime313, 1, 3, by decide, by decide, by decide⟩)

example : ProperPrefix 10 3 31 := by
  apply (properPrefix_iff_append (b := 10) (u := 3) (v := 31) (by decide) (by decide)).mpr
  exact ⟨1, 1, by decide, by decide, by decide⟩

example : ProperPrefix 10 3 313 := by
  apply (properPrefix_iff_append (b := 10) (u := 3) (v := 313) (by decide) (by decide)).mpr
  exact ⟨2, 13, by decide, by decide, by decide⟩

example : 3 < 313 :=
  properPrefix_ascends (b := 10) (u := 3) (v := 313)
    (by decide) (by
      apply (properPrefix_iff_append (b := 10) (u := 3) (v := 313) (by decide) (by decide)).mpr
      exact ⟨2, 13, by decide, by decide, by decide⟩)

example :
    313 / 100 = 3 ∧ 313 % 100 = 13 := by
  exact append_decomposition (b := 10) (u := 3) (v := 313) (k := 2) (r := 13)
    ⟨by decide, by decide⟩

example :
    10 * 1 + 3 < 10^(1 + 1) ∧
      313 = 10^(1 + 1) * 3 + (10 * 1 + 3) := by
  exact append_compose (b := 10) (u := 3) (v := 31) (w := 313)
    (k := 1) (l := 1) (r := 1) (s := 3) (by decide)
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩

example :
    (0 < 10^2 ∧ 300 = 10^2 * 3 + 0) ↔ 300 = 10^2 * 3 := by
  exact append_zero_iff (by decide)

example :
    ProperPrefix 10 3 313 ↔
      ∃ k r, 0 < k ∧ r < 10^k ∧ 313 = 10^k * 3 + r := by
  exact properPrefix_iff_append (b := 10) (u := 3) (v := 313) (by decide) (by decide)

example :
    PrimePrefix 10 3 313 ↔
      Prime 3 ∧ Prime 313 ∧
        ∃ k, 0 < k ∧ 313 / 10^k = 3 ∧ 313 % 10^k < 10^k := by
  exact primePrefix_iff_quotient_remainder (b := 10) (u := 3) (v := 313) (by decide)

#print axioms primePrefix_iff_append
#print axioms primePrefix_iff_quotient_remainder
#print axioms suffix_length_unique
#print axioms append_decomposition
#print axioms append_compose
#print axioms primePrefix_trans

end PrimePrefix
