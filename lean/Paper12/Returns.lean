import Paper12.Criterion

namespace Paper12

/-- Least missing length strictly above k. -/
def FirstAfter (k j : Nat) : Prop :=
  k < j ∧ IsA341282 j ∧ ∀ t, k < t → IsA341282 t → j ≤ t

private theorem chain_le {a b c d e f : Nat} (hb : 0 < b)
    (h₁ : a*b ≤ c*d) (h₂ : c*e ≤ f*b) : a*e ≤ f*d := by
  have h := Nat.le_trans (Nat.mul_le_mul_right e h₁) (by
    rw [Nat.mul_right_comm c d e]; exact Nat.mul_le_mul_right d h₂)
  rw [Nat.mul_right_comm a b e, Nat.mul_right_comm f b d] at h
  exact (Nat.mul_le_mul_right_iff hb).mp h

private theorem chain_lt {a b c d e f : Nat} (_hb : 0 < b) (he : 0 < e)
    (h₁ : a*b < c*d) (h₂ : c*e ≤ f*b) : a*e < f*d := by
  have h := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₁ he) (by
    rw [Nat.mul_right_comm c d e]; exact Nat.mul_le_mul_right d h₂)
  rw [Nat.mul_right_comm a b e, Nat.mul_right_comm f b d] at h
  exact Nat.lt_of_mul_lt_mul_right h

private structure Band where
  lo : Nat
  denLo : Nat
  hi : Nat
  denHi : Nat
  gap : Nat

private def three : Band := ⟨1152,625,2,1,3⟩
private def sixteen : Band := ⟨9,5,2^38,5^16,16⟩
private def nineteen : Band := ⟨2^38,5^16,1152,625,19⟩

/-- Proposed exponent increments for each step of each return interval. The checks
below prove both exponent bounds from the two rational endpoints. -/
private def liftExp (B : Band) (j : Nat) := 
  let es : List Nat := match B.gap with
    | 3 => [0, 4, 7, 10]
    | 16 => [0, 4, 7, 10, 14, 17, 20, 24, 27, 30, 34, 37, 40, 44, 47, 50, 53]
    | _ => [0, 4, 7, 10, 14, 17, 20, 24, 27, 30, 34, 37, 40, 44, 47, 50, 54, 57, 60, 63]
  es[j]?.getD 0

private def Certified (B : Band) (j : Nat) : Bool := Id.run do
  let t := 2^(liftExp B j)
  let a := 10^j
  return decide (t * B.denLo ≤ B.lo * a ∧ B.hi * a ≤ (2*t) * B.denHi ∧
    (if j = B.gap then 9*t * B.denLo ≤ B.lo * (5*a)
     else B.hi * (5*a) ≤ (9*t) * B.denHi))

private def covers (B : Band) := (List.range B.gap).all fun i => Certified B (i+1)

private theorem certified_three : covers three = true := by decide +kernel
private theorem certified_sixteen : covers sixteen = true := by decide +kernel
private theorem certified_nineteen : covers nineteen = true := by decide +kernel

private theorem in_band (h : Nat) (B : Band) (hd : 0 < B.denLo ∧ 0 < B.denHi)
    (cert : covers B = true) (hg : 0 < B.gap)
    (low : B.lo * 2^(10^h).log2 ≤ 10^h * B.denLo)
    (high : 10^h * B.denHi < B.hi * 2^(10^h).log2) :
    FirstAfter (h+1) (h+1+B.gap) := by
  let P := 10^h
  let m := P.log2
  let Q := 2^m
  change B.lo * Q ≤ P * B.denLo at low
  change P * B.denHi < B.hi * Q at high
  have visits (j : Nat) (hj : 0 < j) (hj' : j ≤ B.gap) :
      IsA341282 (h+j+1) ↔ j = B.gap := by
    have hcert := List.all_eq_true.mp cert (j-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hj] at hcert
    let e := liftExp B j
    let t := 2^e
    let a := 10^j
    change decide (_ ∧ _ ∧ _) = true at hcert
    have raw := of_decide_eq_true hcert
    change t*B.denLo ≤ B.lo*a ∧ B.hi*a ≤ 2*t*B.denHi ∧
      (if j = B.gap then 9*t*B.denLo ≤ B.lo*(5*a) else B.hi*(5*a) ≤ 9*t*B.denHi) at raw
    have lower := chain_le hd.1 raw.1 low
    have upper := chain_lt hd.2 (Nat.pow_pos (by decide : 0 < 10) : 0 < a) high raw.2.1
    have E : (10^(h+j)).log2 = m+e := by
      apply Nat.le_antisymm
      · have hlt := (Nat.log2_lt (k := m+e+1) (n := 10^(h+j)) (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 10)))).mpr (by
              simpa [Nat.pow_add, a, P, Q, t, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using upper)
        omega
      · apply (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 10)))).mpr
        simpa [Nat.pow_add, P, Q, t, a, Nat.mul_comm] using lower
    rw [missing_succ_iff, E, Nat.pow_add, Nat.pow_add]
    by_cases ret : j = B.gap
    · have inequality := chain_le hd.1 (if_pos ret ▸ raw.2.2) low
      have target : 9*(2^m*2^e) ≤ 5*(10^h*10^j) := by
        simpa [t, Q, P, a, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using inequality
      exact ⟨fun _ => ret, fun _ => target⟩
    · have inequality := chain_lt hd.2 (by have : 0<a := Nat.pow_pos (by decide); omega : 0<5*a)
          high (if_neg ret ▸ raw.2.2)
      have excluded : 5*(10^h*10^j) < 9*(2^m*2^e) := by
        simpa [t, Q, P, a, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using inequality
      exact ⟨fun bad => by omega, fun eq => False.elim (ret eq)⟩
  refine ⟨by omega, ?_, ?_⟩
  · simpa [Nat.add_right_comm] using (visits B.gap hg (by omega)).mpr rfl
  · intro t ht hm
    by_cases forward : h+1+B.gap ≤ t
    · exact forward
    · have hh := visits (t-(h+1)) (by omega) (by omega)
      have eq : h+(t-(h+1))+1 = t := by omega
      rw [eq] at hh
      have := hh.mp hm
      omega

def gapAt (k : Nat) : Nat :=
  let p := 10^(k-1)
  let q := 2^p.log2
  if 1152*q ≤ 625*p then 3 else if 5^16*p < 2^38*q then 16 else 19

theorem first_return {k : Nat} (hm : IsA341282 k) : FirstAfter k (k+gapAt k) := by
  cases k with
  | zero => have := hm.1; omega
  | succ h =>
    have low := (missing_succ_iff h).mp hm
    have high := Nat.lt_log2_self (n := 10^h)
    unfold gapAt
    simp only [Nat.add_sub_cancel]
    split
    next h₃ =>
      exact in_band h three (by decide) certified_three (by decide)
        (by simpa [three, Nat.mul_comm] using h₃)
        (by simpa [three, Nat.pow_succ', Nat.mul_comm] using high)
    next h₃ =>
      split
      next h₁₆ =>
        exact in_band h sixteen (by decide) certified_sixteen (by decide)
          (by simpa [sixteen, Nat.mul_comm] using low)
          (by simpa [sixteen, Nat.mul_comm] using h₁₆)
      next h₁₆ =>
        exact in_band h nineteen (by decide) certified_nineteen (by decide)
          (by simpa [nineteen, Nat.mul_comm] using Nat.le_of_not_gt h₁₆)
          (by simpa [nineteen, Nat.mul_comm] using Nat.lt_of_not_ge h₃)

/-- The three intervals of the return table, using the ordinary integer logarithm. -/
theorem first_return_partition {k : Nat} (hm : IsA341282 k) :
    let P := 10^(k-1)
    let Q := 2^P.log2
    (1152*Q ≤ 625*P → FirstAfter k (k+3)) ∧
    (5^16*P < 2^38*Q → FirstAfter k (k+16)) ∧
    (625*P < 1152*Q → 2^38*Q ≤ 5^16*P → FirstAfter k (k+19)) := by
  dsimp only
  have h := first_return hm
  unfold gapAt at h
  dsimp only at h
  refine ⟨fun hi => by simpa only [if_pos hi] using h, ?_, ?_⟩
  · intro lo
    have hi : ¬ 1152*2^(10^(k-1)).log2 ≤ 625*10^(k-1) := by
      simp only [Nat.reducePow] at lo; omega
    simpa only [if_neg hi, if_pos lo] using h
  · intro hi lo
    simpa only [if_neg (Nat.not_le.mpr hi), if_neg (Nat.not_lt.mpr lo)] using h

theorem gapAt_cases (k : Nat) : gapAt k = 3 ∨ gapAt k = 16 ∨ gapAt k = 19 := by
  simp only [gapAt]
  split <;> simp_all
  split <;> omega

end Paper12
