import Paper12.Enumeration
import Paper12.Rotation

namespace Paper12
open Rotation (power scale)

/-- Shrink the target next to a rational endpoint until every earlier denominator is excluded. -/
private theorem future_interval (u v N : Nat) (hv : 0 < v) (hu : v < u)
    (h₂ : u+1 < 2*v) :
    ∃ h, N < h ∧ u*scale h < v*power h ∧ v*power h < (u+1)*scale h := by
  let C := 10^N+1
  have hc : 0 < C := by simp [C]
  have order : u*(v*C) < (u*C+1)*v := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm u C v, ← Nat.mul_assoc]; omega
  have top : u*C+1 < 2*(v*C) := by
    have bound := Nat.mul_lt_mul_of_pos_right h₂ hc
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 v C] at bound
    omega
  obtain ⟨h, _, lo, hi⟩ := Rotation.exists_mantissa_between hv hu order top
  rw [Nat.mul_right_comm v C, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm u C] at hi
  have force := Nat.mul_le_mul_right C (show u*scale h+1 ≤ v*power h by omega)
  rw [Nat.add_mul, Nat.one_mul] at force
  refine ⟨h, ?_, lo, ?_⟩
  · apply Nat.lt_of_not_ge; intro early
    have le := Nat.le_trans (Rotation.scale_le_power h)
      (Nat.pow_le_pow_right (by decide : 0 < 10) early)
    change scale h ≤ 10^N at le
    dsimp [C] at force hi
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := C)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    have hle := Nat.mul_le_mul_left (scale h) hc
    simp only [Nat.mul_one] at hle
    omega

private theorem repeat_gap (u g : Nat) (hu : 10000 < u) (ht : u+1 < 20000)
    (band : ∀ P Q : Nat, u*Q < 10000*P → 10000*P < (u+1)*Q →
       9*Q ≤ 5*P ∧ (if 1152*Q ≤ 625*P then 3 else if 5^16*P < 2^38*Q then 16 else 19) = g)
    (N : Nat) : ∃ i, N ≤ i ∧ a342363 i = g := by
  obtain ⟨h, large, lo, hi⟩ := future_interval u 10000 (a341282 N) (by decide) hu ht
  obtain ⟨miss, gap⟩ := band _ _ lo hi
  obtain ⟨i, pos, eq⟩ := enum_surjective ((missing_succ_iff h).mpr miss)
  refine ⟨i, ?_, ?_⟩
  · apply Nat.le_of_not_gt; intro bad
    have := enum_strict bad; omega
  · rw [difference_eq pos, eq]
    exact gap

theorem infinitely_three (N : Nat) : ∃ i, N ≤ i ∧ a342363 i = 3 := by
  apply repeat_gap 19000 3 (by decide) (by decide) _ N
  intro P Q lo hi
  simp only [Nat.reduceAdd, Nat.reducePow] at *
  rw [if_pos (by omega)]; omega

theorem infinitely_sixteen (N : Nat) : ∃ i, N ≤ i ∧ a342363 i = 16 := by
  apply repeat_gap 18005 16 (by decide) (by decide) _ N
  intro P Q lo hi
  simp only [Nat.reduceAdd, Nat.reducePow] at *
  rw [if_neg (by omega), if_pos (by omega)]; omega

theorem infinitely_nineteen (N : Nat) : ∃ i, N ≤ i ∧ a342363 i = 19 := by
  apply repeat_gap 18200 19 (by decide) (by decide) _ N
  intro P Q lo hi
  simp only [Nat.reduceAdd, Nat.reducePow] at *
  rw [if_neg (by omega), if_neg (by omega)]; omega

end Paper12
