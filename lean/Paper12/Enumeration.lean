import Paper12.Returns

namespace Paper12

theorem next_of_first {k j : Nat} (first : FirstAfter k j) : nextMissing k = j := by
  classical
  unfold nextMissing
  have ex : ∃ t, FirstAfter k t := ⟨j, first⟩
  change (if h : ∃ t, FirstAfter k t then Classical.choose h else 0) = j
  rw [dif_pos ex]
  have hc := Classical.choose_spec ex
  exact Nat.le_antisymm (hc.2.2 _ first.1 first.2.1) (first.2.2 _ hc.1 hc.2.1)

theorem certified_log {n m : Nat} (bounds : 2^m ≤ n ∧ n < 2^(m+1)) : n.log2 = m := by
  have pos := Nat.pow_pos (n := m) (by decide : 0 < 2)
  have hn : n ≠ 0 := by omega
  have lo := (Nat.le_log2 hn).mpr bounds.1
  have hi := (Nat.log2_lt hn).mpr bounds.2
  omega

theorem first_four : FirstAfter 0 4 := by
  have h₁ := certified_log (n := 10^1) (m := 3) (by decide)
  have h₂ := certified_log (n := 10^2) (m := 6) (by decide)
  have h₃ := certified_log (n := 10^3) (m := 9) (by decide)
  have four := (missing_succ_iff 3).mpr (by rw [h₃]; decide)
  refine ⟨by decide, four, ?_⟩
  intro t ht hm
  have e : t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t := by omega
  rcases e with rfl | rfl | rfl | h
  · exact False.elim (one_not_missing hm)
  · have hh := (missing_succ_iff 1).mp hm; rw [h₁] at hh; exact False.elim ((by decide +kernel : ¬ _) hh)
  · have hh := (missing_succ_iff 2).mp hm; rw [h₂] at hh; exact False.elim ((by decide +kernel : ¬ _) hh)
  · exact h

theorem enum_first : a341282 1 = 4 := next_of_first first_four

theorem enum_step (i : Nat) : FirstAfter (a341282 i) (a341282 (i+1)) := by
  induction i with
  | zero => rw [enum_first]; exact first_four
  | succ i ih =>
    have h := first_return ih.2.1
    change FirstAfter _ (nextMissing (a341282 (i+1)))
    rwa [next_of_first h]

theorem enum_mem {i : Nat} (hi : 1 ≤ i) : IsA341282 (a341282 i) := by
  cases i with
  | zero => omega
  | succ j => exact (enum_step j).2.1

theorem enum_strict {i j : Nat} (h : i < j) : a341282 i < a341282 j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := (enum_step j).1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
    · exact Nat.lt_trans (ih h') hs
    · exact hs

theorem enum_ge_index (i : Nat) : i ≤ a341282 i := by
  induction i with
  | zero => omega
  | succ i ih => have := (enum_step i).1; omega

theorem enum_surjective {k : Nat} (hk : IsA341282 k) : ∃ i, 1 ≤ i ∧ a341282 i = k := by
  have walk (i : Nat) (h : k ≤ a341282 i) : ∃ j, 1 ≤ j ∧ a341282 j = k := by
    induction i with
    | zero => change k ≤ 0 at h; have := hk.1; omega
    | succ i ih =>
      by_cases prev : k ≤ a341282 i
      · exact ih prev
      · have next := (enum_step i).2.2 k (by omega) hk
        exact ⟨i+1, by omega, by omega⟩
  exact walk k (enum_ge_index k)

/-- There is a first missing length after every natural bound, including zero. -/
theorem next_exists (k : Nat) : FirstAfter k (nextMissing k) := by
  have walk (i : Nat) (large : k < a341282 i) : ∃ j, FirstAfter k j := by
    induction i with
    | zero => change k < 0 at large; omega
    | succ i ih =>
      by_cases prev : k < a341282 i
      · exact ih prev
      · have h := enum_step i
        exact ⟨_, large, h.2.1, fun t ht => h.2.2 t (by omega)⟩
  obtain ⟨j, first⟩ := walk (k+1) (Nat.lt_of_lt_of_le (by omega) (enum_ge_index _))
  rwa [next_of_first first]

theorem enum_unique (f : Nat → Nat) (zero : f 0 = 0)
    (strict : ∀ i j, 1 ≤ i → i < j → f i < f j)
    (mem : ∀ i, 1 ≤ i → IsA341282 (f i))
    (onto : ∀ k, IsA341282 k → ∃ i, 1 ≤ i ∧ f i = k) :
    f = a341282 := by
  funext i
  induction i with
  | zero => exact zero
  | succ i ih =>
    have forward : f i < f (i+1) := by
      cases i with
      | zero => rw [zero]; exact (mem 1 (by decide)).1
      | succ i => exact strict _ _ (by omega) (by omega)
    have h : FirstAfter (f i) (f (i+1)) := by
      refine ⟨forward, mem _ (by omega), ?_⟩
      intro t ht hm
      obtain ⟨j, hj, rfl⟩ := onto t hm
      by_cases high : i+1 < j
      · exact Nat.le_of_lt (strict _ _ (by omega) high)
      · have : j = i+1 := by
          by_cases low : j < i
          · have := strict j i hj low; omega
          · by_cases eq : j = i
            · subst j; omega
            · omega
        rw [this]; exact Nat.le_refl _
    change f (i+1) = nextMissing (a341282 i)
    rw [← ih, next_of_first h]

theorem enum_return {i : Nat} (hi : 1 ≤ i) :
    a341282 (i+1) = a341282 i + gapAt (a341282 i) := next_of_first (first_return (enum_mem hi))

theorem difference_eq {i : Nat} (hi : 1 ≤ i) : a342363 i = gapAt (a341282 i) := by
  unfold a342363; rw [enum_return hi]; omega

theorem three_gaps {i : Nat} (hi : 1 ≤ i) :
    a342363 i = 3 ∨ a342363 i = 16 ∨ a342363 i = 19 := by
  rw [difference_eq hi]; exact gapAt_cases _

/-- Any two distinct missing decimal lengths are at least three apart. -/
theorem missing_separation {k l : Nat} (hk : IsA341282 k) (hl : IsA341282 l)
    (hkl : k < l) : 3 ≤ l - k := by
  have hnext := first_return hk
  have hbound := hnext.2.2 l hkl hl
  rcases gapAt_cases k with hgap | hgap | hgap
  · rw [hgap] at hbound
    omega
  · rw [hgap] at hbound
    omega
  · rw [hgap] at hbound
    omega

/-- For distinct missing decimal lengths, either directed difference is at least three. -/
theorem missing_lengths_separated {k l : Nat} (hk : IsA341282 k) (hl : IsA341282 l)
    (hne : k ≠ l) : 3 ≤ k - l ∨ 3 ≤ l - k := by
  by_cases hkl : k < l
  · exact Or.inr (missing_separation hk hl hkl)
  · have hlk : l < k := by omega
    exact Or.inl (missing_separation hl hk hlk)

end Paper12
