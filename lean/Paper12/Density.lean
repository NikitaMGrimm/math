import Paper12.Criterion
import Paper12.Rotation

namespace Paper12

theorem count_eq_rotation (N : Nat) : count N = Rotation.count N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    classical
    have h : IsA341282 (N+1) ↔ Rotation.missing N = true :=
      (missing_succ_iff N).trans (Rotation.missing_iff N).symm
    simp only [count, Rotation.count, Rotation.tally, h, ih]

/-- All rational lower cuts of log base two of 10/9. -/
theorem density_lower {p q : Nat} (h : 9^q * 2^p < 10^q) :
    ∃ M, ∀ N, M ≤ N → p*N < q*count N := by
  simpa only [count_eq_rotation] using Rotation.eventually_gt h

/-- All rational upper cuts of the same density. -/
theorem density_upper {p q : Nat} (h : 10^q < 9^q * 2^p) :
    ∃ M, ∀ N, M ≤ N → q*count N < p*N := by
  simpa only [count_eq_rotation] using Rotation.eventually_lt h

theorem density_decimal_bounds :
    ∃ M, ∀ N, M ≤ N → 15200*N < 100000*count N ∧ 100000*count N < 15201*N := by
  obtain ⟨a, ha⟩ := density_lower (p := 15200) (q := 100000) (by decide +kernel)
  obtain ⟨b, hb⟩ := density_upper (p := 15201) (q := 100000) (by decide +kernel)
  exact ⟨max a b, fun N hN => ⟨ha _ (by omega), hb _ (by omega)⟩⟩

end Paper12
