import Std

/-!
# Rational rotation bounds for powers of ten

All positions and interval endpoints are compared by integer cross multiplication.
-/

namespace Paper12.Rotation

def power (H : Nat) : Nat := 10 ^ H

def level (H : Nat) : Nat := Nat.log2 (power H)

def scale (H : Nat) : Nat := 2 ^ level H

/-- Membership of the normalized power in the upper interval starting at u/v. -/
def above (u v H : Nat) : Bool := decide (u * scale H ≤ v * power H)

/-- Count a Boolean predicate at the exponents 0 through N - 1. -/
def tally (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | N + 1 => tally test N + if test N then 1 else 0

def tailCount (u v N : Nat) : Nat := tally (above u v) N

def missing : Nat → Bool := above 9 5

def count (N : Nat) : Nat := tally missing N

theorem missing_iff (H : Nat) :
    missing H = true ↔ 9 * 2 ^ Nat.log2 (10 ^ H) ≤ 5 * 10 ^ H := by
  simp [missing, above, scale, level, power]

theorem scale_le_power (H : Nat) : scale H ≤ power H :=
  Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 10)))

theorem power_lt_two_scale (H : Nat) : power H < 2 * scale H := by
  simpa only [scale, level, Nat.pow_succ, Nat.mul_comm] using
    (Nat.lt_log2_self (n := power H))

private theorem power_pos (H : Nat) : 0 < power H := Nat.pow_pos (by decide)

private theorem scale_pos (H : Nat) : 0 < scale H := Nat.pow_pos (by decide)

theorem tally_le (test : Nat → Bool) (N : Nat) : tally test N ≤ N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih =>
    cases h : test N <;> simp [tally, h] <;> omega

theorem tally_mono {a b : Nat → Bool}
    (h : ∀ H, a H = true → b H = true) (N : Nat) : tally a N ≤ tally b N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih =>
    cases ha : a N with
    | false => cases hb : b N <;> simp [tally, ha, hb] <;> omega
    | true => simp [tally, ha, h N ha, ih]

private def sumFrom (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumFrom f start N + f (start + N)

private theorem sumFrom_append (f : Nat → Nat) (start a b : Nat) :
    sumFrom f start (a + b) = sumFrom f start a + sumFrom f (start + a) b := by
  induction b with
  | zero => simp [sumFrom]
  | succ b ih =>
    rw [Nat.add_succ]
    change sumFrom f start (a + b) + f (start + (a + b)) =
      sumFrom f start a + (sumFrom f (start + a) b + f ((start + a) + b))
    rw [ih, Nat.add_assoc start a b, Nat.add_assoc]

private def carryCount (k N : Nat) : Nat := tailCount (2 * scale k) (power k) N

private theorem level_add_carry (k H : Nat) :
    level (k + H) = level k + level H +
      (if above (2 * scale k) (power k) H then 1 else 0) := by
  have low : 2 ^ (level k + level H) ≤ power (k + H) := by
    simpa only [scale, power, Nat.pow_add] using
      Nat.mul_le_mul (scale_le_power k) (scale_le_power H)
  have high : power (k + H) < 2 ^ ((level k + level H + 1) + 1) := by
    have h := Nat.mul_lt_mul_of_lt_of_lt (power_lt_two_scale k) (power_lt_two_scale H)
    simpa only [scale, power, Nat.add_assoc, Nat.pow_add, Nat.pow_one, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] using h
  have exactCarry : 2 ^ (level k + level H + 1) ≤ power (k + H) ↔
      (2 * scale k) * scale H ≤ power k * power H := by
    simp only [scale, power, Nat.pow_add, Nat.pow_one, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm]
  have hlo := (Nat.le_log2 (Nat.ne_of_gt (power_pos (k + H)))).2 low
  have hhi := (Nat.log2_lt (Nat.ne_of_gt (power_pos (k + H)))).2 high
  change level k + level H ≤ level (k + H) at hlo
  change level (k + H) < level k + level H + 1 + 1 at hhi
  by_cases h : (2 * scale k) * scale H ≤ power k * power H
  · have hc := (Nat.le_log2 (Nat.ne_of_gt (power_pos (k + H)))).2 (exactCarry.2 h)
    change level k + level H + 1 ≤ level (k + H) at hc
    simp only [above, decide_eq_true h, if_true]
    omega
  · have hc := (Nat.log2_lt (Nat.ne_of_gt (power_pos (k + H)))).2
        (Nat.lt_of_not_ge (fun h' => h (exactCarry.1 h')))
    change level (k + H) < level k + level H + 1 at hc
    simp only [above, decide_eq_false_iff_not.mpr h, Bool.false_eq_true, if_false]
    omega

private theorem sumFrom_level (k N : Nat) :
    sumFrom level k N = sumFrom level 0 N + N * level k + carryCount k N := by
  induction N with
  | zero => simp [sumFrom, carryCount, tailCount, tally]
  | succ N ih =>
    simp only [sumFrom, ih, level_add_carry k N, Nat.zero_add, Nat.succ_mul,
      carryCount, tailCount, tally]
    omega

/-- The two finite carries differ by the corresponding linear logarithm terms. -/
theorem carry_balance (k N : Nat) :
    tailCount (2 * scale k) (power k) N + N * level k =
      tailCount (2 * scale N) (power N) k + k * level N := by
  have hn := sumFrom_append level 0 k N
  have hk := sumFrom_append level 0 N k
  rw [Nat.add_comm k N] at hn
  rw [hk, Nat.zero_add, Nat.zero_add, sumFrom_level k N, sumFrom_level N k] at hn
  simpa [carryCount] using (show carryCount k N + N * level k =
      carryCount N k + k * level N by omega)

private theorem growth_bound {a b : Nat} (hab : a < b) (N : Nat) :
    (a + N) * a ^ N ≤ a * b ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : (a + (N + 1)) * a ≤ (a + N) * b := by
      calc
        (a + (N + 1)) * a ≤ (a + N) * (a + 1) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          omega
        _ ≤ (a + N) * b := Nat.mul_le_mul_left _ hab
    calc
      (a + (N + 1)) * a ^ (N + 1) = ((a + (N + 1)) * a) * a ^ N := by
        rw [Nat.pow_succ]
        ac_rfl
      _ ≤ ((a + N) * b) * a ^ N := Nat.mul_le_mul_right _ hs
      _ = ((a + N) * a ^ N) * b := by ac_rfl
      _ ≤ (a * b ^ N) * b := Nat.mul_le_mul_right _ ih
      _ = a * b ^ (N + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- A strict ratio of positive integers eventually exceeds a fixed multiplier. -/
theorem growth {a b C N : Nat} (ha : 0 < a) (hab : a < b)
    (hN : a * C < N) : C * a ^ N < b ^ N := by
  apply Nat.lt_of_mul_lt_mul_left (a := a)
  calc
    a * (C * a ^ N) = (a * C) * a ^ N := by rw [Nat.mul_assoc]
    _ < (a + N) * a ^ N :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos ha)
    _ ≤ a * b ^ N := growth_bound hab N

private theorem power_block (k q N : Nat) : (power k ^ q) ^ N = power N ^ (q * k) := by
  simp only [power, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem orbit_tail_lower {p q k : Nat}
    (hp : 2 ^ (q * level k + p) < power k ^ q) :
    ∃ N₀, ∀ N, N₀ ≤ N → p * N < q * carryCount k N := by
  let a := 2 ^ (q * level k + p)
  let b := power k ^ q
  refine ⟨a * 2 ^ (q * k) + 1, ?_⟩
  intro N hN
  have ht := growth (a := a) (b := b) (C := 2 ^ (q * k))
    (Nat.pow_pos (by decide : 0 < 2)) hp (by omega : a * 2 ^ (q * k) < N)
  have hlog : 2 ^ (q * k + (q * level k + p) * N) < 2 ^ ((level N + 1) * (q * k)) := by
    calc
      2 ^ (q * k + (q * level k + p) * N) = 2 ^ (q * k) * a ^ N := by
        rw [Nat.pow_add, Nat.pow_mul 2 (q * level k + p) N]
      _ < b ^ N := ht
      _ = power N ^ (q * k) := power_block k q N
      _ ≤ 2 ^ ((level N + 1) * (q * k)) := by
        rw [Nat.pow_mul 2 (level N + 1) (q * k)]
        exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := power N))) _
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hlog
  have he := carry_balance k N
  have heq := congrArg (q * ·) he
  simp only [carryCount, tailCount, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at h heq ⊢
  omega

private theorem orbit_tail_upper {p q k : Nat}
    (hp : power k ^ q < 2 ^ (q * level k + p)) :
    ∃ N₀, ∀ N, N₀ ≤ N → q * carryCount k N < p * N := by
  let a := power k ^ q
  let b := 2 ^ (q * level k + p)
  refine ⟨a * 2 ^ (q * k) + 1, ?_⟩
  intro N hN
  have ht := growth (a := a) (b := b) (C := 2 ^ (q * k))
    (Nat.pow_pos (power_pos k)) hp (by omega : a * 2 ^ (q * k) < N)
  have hlog : 2 ^ (q * k + level N * (q * k)) < 2 ^ ((q * level k + p) * N) := by
    calc
      2 ^ (q * k + level N * (q * k)) ≤ 2 ^ (q * k) * power N ^ (q * k) := by
        rw [Nat.pow_add, Nat.pow_mul 2 (level N) (q * k)]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (scale_le_power N) _)
      _ = 2 ^ (q * k) * a ^ N := by rw [power_block]
      _ < b ^ N := ht
      _ = 2 ^ ((q * level k + p) * N) := (Nat.pow_mul 2 (q * level k + p) N).symm
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hlog
  have heq := congrArg (q * ·) (carry_balance k N)
  have hC := Nat.mul_le_mul_left q (tally_le (above (2 * scale N) (power N)) k)
  simp only [carryCount, tailCount, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at h heq hC ⊢
  omega

private theorem gcd_five_two_pow (m : Nat) : Nat.gcd 5 (2 ^ m) = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    apply Nat.eq_one_of_dvd_one
    simpa only [ih, show Nat.gcd 5 2 = 1 from by decide, Nat.one_mul] using
      Nat.gcd_mul_right_dvd_mul_gcd 5 (2 ^ m) 2

theorem power_ne_two_pow {k : Nat} (hk : 0 < k) (m : Nat) : power k ≠ 2 ^ m := by
  have hd : 5 ∣ power k := by
    cases k with
    | zero => omega
    | succ k =>
      change 5 ∣ 10 ^ (k + 1)
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left_of_dvd (by decide : 5 ∣ 10) _
  intro h
  rw [h] at hd
  have h' := Nat.dvd_gcd (Nat.dvd_refl 5) hd
  rw [gcd_five_two_pow] at h'
  exact (by decide : ¬ (5 ∣ 1)) h'

private theorem length_le_of_nodup_subset {xs ys : List Nat}
    (hn : xs.Nodup) (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnot, hxs⟩ := List.nodup_cons.mp hn
    have hmem : x ∈ ys := hsub List.mem_cons_self
    have h' : xs ⊆ ys.erase x := by
      intro a ha
      have hne : a ≠ x := by
        intro he
        exact hnot (he ▸ ha)
      exact (List.mem_erase_of_ne hne).2 (hsub (List.mem_cons_of_mem x ha))
    have hlen := ih hxs h'
    rw [List.length_erase_of_mem hmem] at hlen
    have hpos := List.length_pos_of_mem hmem
    simp only [List.length_cons]
    omega

private theorem repeat_bucket (R : Nat) (f : Nat → Nat)
    (small : ∀ i ≤ R, f i < R) : ∃ i j, i < j ∧ j ≤ R ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  have hd : ((List.range (R + 1)).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    intro heq
    have hj' : j < R + 1 := by simpa only [List.length_range] using hj
    exact h ⟨i, j, hij, Nat.le_of_lt_succ hj', heq⟩
  have hs : (List.range (R + 1)).map f ⊆ List.range R := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (small i (Nat.le_of_lt_succ (List.mem_range.mp hi)))
  have hlen := length_le_of_nodup_subset hd hs
  simp only [List.length_map, List.length_range] at hlen
  omega

private def bucket (R H : Nat) : Nat := R * power H / scale H

private theorem bucket_lower (R H : Nat) : R ≤ bucket R H :=
  (Nat.le_div_iff_mul_le (scale_pos H)).2 (Nat.mul_le_mul_left R (scale_le_power H))

private theorem bucket_upper {R : Nat} (hR : 0 < R) (H : Nat) : bucket R H < 2 * R := by
  apply (Nat.div_lt_iff_lt_mul (scale_pos H)).2
  calc
    R * power H < R * (2 * scale H) := Nat.mul_lt_mul_of_pos_left (power_lt_two_scale H) hR
    _ = (2 * R) * scale H := by ac_rfl

private theorem close_products (R i j : Nat) (h : bucket R i = bucket R j) :
    R * (power j * scale i) < (R + 1) * (power i * scale j) := by
  have upper : R * power j < (bucket R i + 1) * scale j := by
    rw [h]
    exact (Nat.div_lt_iff_lt_mul (scale_pos j)).1 (Nat.lt_succ_self _)
  have lower : bucket R i * scale i ≤ R * power i :=
    (Nat.le_div_iff_mul_le (scale_pos i)).1 (Nat.le_refl _)
  calc
    R * (power j * scale i) = (R * power j) * scale i := by rw [Nat.mul_assoc]
    _ < ((bucket R i + 1) * scale j) * scale i :=
      Nat.mul_lt_mul_of_pos_right upper (scale_pos i)
    _ = bucket R i * scale i * scale j + scale i * scale j := by
      simp only [Nat.add_mul, Nat.one_mul]
      rw [show bucket R i * scale j * scale i = bucket R i * scale i * scale j by ac_rfl,
        Nat.mul_comm (scale j) (scale i)]
    _ ≤ (R * power i) * scale j + power i * scale j :=
      Nat.add_le_add (Nat.mul_le_mul_right _ lower) (Nat.mul_le_mul_right _ (scale_le_power i))
    _ = (R + 1) * (power i * scale j) := by simp [Nat.add_mul, Nat.mul_assoc]

private theorem level_mono {i j : Nat} (h : i ≤ j) : level i ≤ level j :=
  (Nat.le_log2 (Nat.ne_of_gt (power_pos j))).2
    (Nat.le_trans (scale_le_power i) (Nat.pow_le_pow_right (by decide : 0 < 10) h))

private theorem small_step {R : Nat} (hR : 0 < R) :
    ∃ k m, 0 < k ∧
      ((2 ^ m < power k ∧ R * power k < (R + 1) * 2 ^ m) ∨
        (power k < 2 ^ m ∧ R * 2 ^ m < (R + 1) * power k)) := by
  let f (H : Nat) := bucket R H - R
  have hf : ∀ H ≤ R, f H < R := by
    intro H _
    have hl := bucket_lower R H
    have hu := bucket_upper hR H
    dsimp [f]
    omega
  obtain ⟨i, j, hij, _, heq⟩ := repeat_bucket R f hf
  have hbij : bucket R i = bucket R j := by
    have hbi := bucket_lower R i
    have hbj := bucket_lower R j
    dsimp [f] at heq
    omega
  let k := j - i
  let m := level j - level i
  have hi : i + k = j := Nat.add_sub_of_le (Nat.le_of_lt hij)
  have hm : level i + m = level j := Nat.add_sub_of_le (level_mono (Nat.le_of_lt hij))
  have hkp : 0 < k := by dsimp [k]; omega
  have hp : power j = power i * power k := by
    rw [← hi]
    simp only [power, Nat.pow_add]
  have hs : scale j = scale i * 2 ^ m := by
    simp only [scale, ← hm, Nat.pow_add]
  have h1 := close_products R i j hbij
  have h2 := close_products R j i hbij.symm
  rw [hp, hs] at h1 h2
  refine ⟨k, m, hkp, ?_⟩
  rcases Nat.lt_or_gt_of_ne (power_ne_two_pow hkp m) with hl | hu
  · right
    refine ⟨hl, Nat.lt_of_mul_lt_mul_left (a := power i * scale i) ?_⟩
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h2
  · left
    refine ⟨hu, Nat.lt_of_mul_lt_mul_left (a := power i * scale i) ?_⟩
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h1

private theorem close_cross {R a b x y : Nat} (hr : x < R) (hx : 0 < x)
    (hxy : x < y) (hab : R * a < (R + 1) * b) : a * x < b * y := by
  have hr' : (R + 1) * x ≤ R * y := by
    calc
      (R + 1) * x = R * x + x := by simp [Nat.add_mul]
      _ ≤ R * x + R := Nat.add_le_add_left (Nat.le_of_lt hr) _
      _ = R * (x + 1) := by simp [Nat.mul_add]
      _ ≤ R * y := Nat.mul_le_mul_left _ hxy
  apply Nat.lt_of_mul_lt_mul_left (a := R)
  calc
    R * (a * x) = (R * a) * x := by rw [Nat.mul_assoc]
    _ < ((R + 1) * b) * x := Nat.mul_lt_mul_of_pos_right hab hx
    _ = ((R + 1) * x) * b := by ac_rfl
    _ ≤ (R * y) * b := Nat.mul_le_mul_right _ hr'
    _ = R * (b * y) := by ac_rfl

private theorem adjacent_crossing (P : Nat → Prop) [DecidablePred P] (h0 : ¬ P 0)
    {N : Nat} (hN : P N) : ∃ i, ¬ P i ∧ P (i + 1) := by
  induction N with
  | zero => exact False.elim (h0 hN)
  | succ N ih =>
    by_cases h : P N
    · exact ih h
    · exact ⟨N, h, hN⟩

private theorem between_powers {a b u v w z : Nat} (hb : 0 < b) (ha : b < a)
    (hv : 0 < v) (huv : v < u) (hstep : a * (u * z) < b * (w * v)) :
    ∃ t, 0 < t ∧ u * b ^ t < v * a ^ t ∧ z * a ^ t < w * b ^ t := by
  let N := b * u + 1
  have hg : u * b ^ N < a ^ N := growth hb ha (Nat.lt_succ_self _)
  have hN : u * b ^ N < v * a ^ N :=
    Nat.lt_of_lt_of_le hg (by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (a ^ N) hv))
  obtain ⟨i, hi, hi'⟩ := adjacent_crossing (fun i => u * b ^ i < v * a ^ i)
    (by simpa only [Nat.pow_zero, Nat.mul_one] using Nat.not_lt_of_ge (Nat.le_of_lt huv)) hN
  refine ⟨i + 1, Nat.succ_pos _, hi', Nat.lt_of_mul_lt_mul_left (a := v) ?_⟩
  have hpre : v * a ^ i ≤ u * b ^ i := Nat.le_of_not_gt hi
  calc
    v * (z * a ^ (i + 1)) = (v * a ^ i) * (z * a) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ (u * b ^ i) * (z * a) := Nat.mul_le_mul_right _ hpre
    _ = (a * (u * z)) * b ^ i := by ac_rfl
    _ < (b * (w * v)) * b ^ i := Nat.mul_lt_mul_of_pos_right hstep (Nat.pow_pos hb)
    _ = v * (w * b ^ (i + 1)) := by rw [Nat.pow_succ]; ac_rfl

private theorem level_eq {k e : Nat} (hlo : 2 ^ e ≤ power k)
    (hhi : power k < 2 ^ (e + 1)) : level k = e := by
  have hl := (Nat.le_log2 (Nat.ne_of_gt (power_pos k))).2 hlo
  have hu := (Nat.log2_lt (Nat.ne_of_gt (power_pos k))).2 hhi
  change e ≤ level k at hl
  change level k < e + 1 at hu
  omega

/-- A nonempty rational open interval strictly inside (1,2) contains an orbit point. -/
theorem exists_mantissa_between {u v w z : Nat} (hv : 0 < v) (huv : v < u)
    (horder : u * z < w * v) (hwz : w < 2 * z) :
    ∃ k, 0 < k ∧ u * scale k < v * power k ∧ z * power k < w * scale k := by
  have hu : 0 < u := by omega
  have hz : 0 < z := by omega
  have hw : 0 < w := by
    by_cases h : w = 0
    · simp [h] at horder
    · omega
  let R := 2 * (u * z) + 1
  obtain ⟨k, m, hk, hstep | hstep⟩ := small_step (R := R) (by dsimp [R]; omega)
  · have hcross := close_cross (x := u * z) (y := w * v) (by dsimp [R]; omega)
      (Nat.mul_pos hu hz) horder hstep.2
    obtain ⟨t, ht, hlo, hhi⟩ := between_powers
      (Nat.pow_pos (by decide : 0 < 2)) hstep.1 hv huv hcross
    have hexp : power (k * t) = power k ^ t := Nat.pow_mul 10 k t
    have htwo : 2 ^ (m * t) = (2 ^ m) ^ t := Nat.pow_mul 2 m t
    have hel : level (k * t) = m * t := by
      apply level_eq
      · rw [hexp, htwo]
        exact Nat.pow_le_pow_left (Nat.le_of_lt hstep.1) _
      · rw [hexp, Nat.pow_succ, htwo, Nat.mul_comm ((2 ^ m) ^ t) 2]
        apply Nat.lt_of_mul_lt_mul_left (a := z)
        calc
          z * power k ^ t < w * (2 ^ m) ^ t := hhi
          _ ≤ (2 * z) * (2 ^ m) ^ t := Nat.mul_le_mul_right _ (Nat.le_of_lt hwz)
          _ = z * (2 * (2 ^ m) ^ t) := by ac_rfl
    exact ⟨k * t, Nat.mul_pos hk ht,
      by simpa only [scale, hel, hexp, htwo] using hlo,
      by simpa only [scale, hel, hexp, htwo] using hhi⟩
  · have horder' : (2 * z) * u < (2 * v) * w := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_lt_mul_of_pos_left horder (by decide : 0 < 2)
    have hcross := close_cross (x := (2 * z) * u) (y := (2 * v) * w)
      (by dsimp [R]; rw [show 2 * z * u = 2 * (u * z) by ac_rfl]; omega)
      (Nat.mul_pos (by omega) hu) horder' hstep.2
    obtain ⟨t, ht, hlo, hhi⟩ := between_powers (power_pos k) hstep.1 hw hwz hcross
    have hexp : power (k * t) = power k ^ t := Nat.pow_mul 10 k t
    have htwo : 2 ^ (m * t) = (2 ^ m) ^ t := Nat.pow_mul 2 m t
    have hhi' : power (k * t) < 2 ^ (m * t) := by
      rw [hexp, htwo]
      exact Nat.pow_lt_pow_left hstep.1 (Nat.ne_of_gt ht)
    have hlog := (Nat.log2_lt (Nat.ne_of_gt (power_pos (k * t)))).2 hhi'
    let e := m * t - 1
    have he : m * t = e + 1 := by dsimp [e]; omega
    have hscale : (2 ^ m) ^ t = 2 * (2 ^ e) := by
      rw [← htwo, he, Nat.pow_succ, Nat.mul_comm]
    have hlo' : 2 ^ e < power (k * t) := by
      rw [hexp]
      apply Nat.lt_of_mul_lt_mul_left (a := 2)
      calc
        2 * 2 ^ e = (2 ^ m) ^ t := hscale.symm
        _ < 2 * power k ^ t := by
          apply Nat.lt_of_mul_lt_mul_left (a := u)
          calc
            u * (2 ^ m) ^ t < (2 * v) * power k ^ t := hhi
            _ ≤ (2 * u) * power k ^ t :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt huv))
            _ = u * (2 * power k ^ t) := by ac_rfl
    have hel : level (k * t) = e := level_eq (Nat.le_of_lt hlo') (he ▸ hhi')
    rw [hscale, ← hexp] at hlo hhi
    refine ⟨k * t, Nat.mul_pos hk ht, ?_, ?_⟩
    · apply Nat.lt_of_mul_lt_mul_left (a := 2)
      simpa only [scale, hel, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hhi
    · apply Nat.lt_of_mul_lt_mul_left (a := 2)
      simpa only [scale, hel, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hlo

private theorem binomial_bound {R : Nat} (hR : 0 < R) (q : Nat) :
    R * (R + 1) ^ q ≤ (R + 3 ^ q) * R ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hS : 0 < 3 ^ q := Nat.pow_pos (by decide)
    have h1 : R ≤ 3 ^ q * R := by
      simpa only [Nat.one_mul] using (Nat.mul_le_mul_right R hS)
    have h2 : 3 ^ q ≤ 3 ^ q * R := by
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (3 ^ q) hR)
    have hmul : (R + 3 ^ q) * (R + 1) ≤ (R + 3 ^ (q + 1)) * R := by
      rw [Nat.pow_succ]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      rw [show 3 ^ q * 3 * R = 3 * (3 ^ q * R) by ac_rfl]
      omega
    calc
      R * (R + 1) ^ (q + 1) = (R * (R + 1) ^ q) * (R + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ ((R + 3 ^ q) * R ^ q) * (R + 1) := Nat.mul_le_mul_right _ ih
      _ = ((R + 3 ^ q) * (R + 1)) * R ^ q := by ac_rfl
      _ ≤ ((R + 3 ^ (q + 1)) * R) * R ^ q := Nat.mul_le_mul_right _ hmul
      _ = (R + 3 ^ (q + 1)) * R ^ (q + 1) := by rw [Nat.pow_succ R q]; ac_rfl

private theorem small_perturbation {a b : Nat} (hab : a < b) (M q : Nat) :
    ∃ R, M < R ∧ a * (R + 1) ^ q < b * R ^ q := by
  let R := M + a * 3 ^ q + 1
  have hR : M < R := by dsimp [R]; omega
  have hrs : a * 3 ^ q < R := by dsimp [R]; omega
  have hpos : 0 < R := by omega
  have hc : a * (R + 3 ^ q) < b * R := by
    calc
      a * (R + 3 ^ q) = a * R + a * 3 ^ q := Nat.mul_add _ _ _
      _ < a * R + R := Nat.add_lt_add_left hrs _
      _ = (a + 1) * R := by simp [Nat.add_mul]
      _ ≤ b * R := Nat.mul_le_mul_right _ hab
  refine ⟨R, hR, Nat.lt_of_mul_lt_mul_left (a := R) ?_⟩
  calc
    R * (a * (R + 1) ^ q) = a * (R * (R + 1) ^ q) := by ac_rfl
    _ ≤ a * ((R + 3 ^ q) * R ^ q) := Nat.mul_le_mul_left _ (binomial_bound hpos q)
    _ = (a * (R + 3 ^ q)) * R ^ q := by rw [Nat.mul_assoc]
    _ < (b * R) * R ^ q := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hpos)
    _ = R * (b * R ^ q) := by ac_rfl

private theorem widen {x y R : Nat} (hxy : x < y) (hx : x < R) :
    x * (R + 1) < y * R := by
  calc
    x * (R + 1) = x * R + x := by simp [Nat.mul_add]
    _ < x * R + R := Nat.add_lt_add_left hx _
    _ = (x + 1) * R := by simp [Nat.add_mul]
    _ ≤ y * R := Nat.mul_le_mul_right _ hxy

theorem above_implies {u v w z H : Nat} (hz : 0 < z) (h : u * z ≤ w * v)
    (hAbove : above w z H = true) : above u v H = true := by
  apply decide_eq_true
  apply Nat.le_of_mul_le_mul_left (c := z)
  · calc
      z * (u * scale H) = (u * z) * scale H := by ac_rfl
      _ ≤ (w * v) * scale H := Nat.mul_le_mul_right _ h
      _ = v * (w * scale H) := by ac_rfl
      _ ≤ v * (z * power H) := Nat.mul_le_mul_left _ (of_decide_eq_true hAbove)
      _ = z * (v * power H) := by ac_rfl
  · exact hz

theorem tailCount_mono {u v w z : Nat} (hz : 0 < z) (h : u * z ≤ w * v) (N : Nat) :
    tailCount w z N ≤ tailCount u v N :=
  tally_mono (fun _ hn => above_implies hz h hn) N

private theorem ratio_lower {A B x y p q : Nat} (hy : 0 < y)
    (hp : B ^ q * 2 ^ p < A ^ q) (hc : A * y ≤ B * x) : y ^ q * 2 ^ p < x ^ q := by
  have hc' : A ^ q * y ^ q ≤ B ^ q * x ^ q := by
    simpa only [Nat.mul_pow] using (Nat.pow_le_pow_left hc q)
  apply Nat.lt_of_mul_lt_mul_left (a := B ^ q)
  calc
    B ^ q * (y ^ q * 2 ^ p) = (B ^ q * 2 ^ p) * y ^ q := by ac_rfl
    _ < A ^ q * y ^ q := Nat.mul_lt_mul_of_pos_right hp (Nat.pow_pos hy)
    _ ≤ B ^ q * x ^ q := hc'

private theorem ratio_upper {A B x y p q : Nat} (hy : 0 < y)
    (hp : A ^ q < B ^ q * 2 ^ p) (hc : B * x ≤ A * y) : x ^ q < y ^ q * 2 ^ p := by
  have hc' : B ^ q * x ^ q ≤ A ^ q * y ^ q := by
    simpa only [Nat.mul_pow] using (Nat.pow_le_pow_left hc q)
  apply Nat.lt_of_mul_lt_mul_left (a := B ^ q)
  calc
    B ^ q * x ^ q ≤ A ^ q * y ^ q := hc'
    _ < (B ^ q * 2 ^ p) * y ^ q := Nat.mul_lt_mul_of_pos_right hp (Nat.pow_pos hy)
    _ = B ^ q * (y ^ q * 2 ^ p) := by ac_rfl

/-- A rational lower bound for the density of the upper interval [u/v,2). -/
theorem eventually_tail_gt {u v p q : Nat} (hv : 0 < v) (huv : v < u) (hu : u < 2 * v)
    (hp : u ^ q * 2 ^ p < (2 * v) ^ q) :
    ∃ N₀, ∀ N, N₀ ≤ N → p * N < q * tailCount u v N := by
  have hu' : 0 < u := by omega
  obtain ⟨R, hR, hsmall⟩ := small_perturbation hp u q
  have hp' : (u * (R + 1)) ^ q * 2 ^ p < ((2 * v) * R) ^ q := by
    simpa only [Nat.mul_pow, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsmall
  have horder : ((2 * v) * R) * u < (2 * v) * (u * (R + 1)) := by
    have hpos : 0 < (2 * v) * u := Nat.mul_pos (by omega) hu'
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self R) hpos)
  obtain ⟨k, _, hlo, hhi⟩ := exists_mantissa_between
    (Nat.mul_pos hu' (Nat.succ_pos _)) (widen hu hR) horder (by omega : 2 * v < 2 * u)
  have hpow := ratio_lower (scale_pos k) hp' (Nat.le_of_lt hlo)
  have hcompare : 2 ^ (q * level k + p) < power k ^ q := by
    rw [Nat.pow_add, Nat.mul_comm q (level k), Nat.pow_mul (2 : Nat) (level k) q]
    exact hpow
  obtain ⟨N₀, hN₀⟩ := orbit_tail_lower hcompare
  have hle : u * power k ≤ (2 * scale k) * v := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.le_of_lt hhi
  refine ⟨N₀, fun N hN => Nat.lt_of_lt_of_le (hN₀ N hN) ?_⟩
  exact Nat.mul_le_mul_left q (tailCount_mono (power_pos k) hle N)

/-- A rational upper bound for the density of the upper interval [u/v,2). -/
theorem eventually_tail_lt {u v p q : Nat} (hv : 0 < v) (huv : v < u) (hu : u < 2 * v)
    (hp : (2 * v) ^ q < u ^ q * 2 ^ p) :
    ∃ N₀, ∀ N, N₀ ≤ N → q * tailCount u v N < p * N := by
  have hu' : 0 < u := by omega
  obtain ⟨R, hR, hsmall⟩ := small_perturbation hp v q
  have hp' : ((2 * v) * (R + 1)) ^ q < (u * R) ^ q * 2 ^ p := by
    simpa only [Nat.mul_pow, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsmall
  have horder : (2 * v) * (u * R) < ((2 * v) * (R + 1)) * u := by
    have hpos : 0 < (2 * v) * u := Nat.mul_pos (by omega) hu'
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self R) hpos)
  have hhi' : (2 * v) * (R + 1) < 2 * (u * R) := by
    simpa only [Nat.mul_assoc] using (Nat.mul_lt_mul_of_pos_left (widen huv hR)
      (by decide : 0 < 2))
  obtain ⟨k, _, hlo, hhi⟩ := exists_mantissa_between hu' hu horder hhi'
  have hpow := ratio_upper (scale_pos k) hp' (Nat.le_of_lt hhi)
  have hcompare : power k ^ q < 2 ^ (q * level k + p) := by
    rw [Nat.pow_add, Nat.mul_comm q (level k), Nat.pow_mul (2 : Nat) (level k) q]
    exact hpow
  obtain ⟨N₀, hN₀⟩ := orbit_tail_upper hcompare
  have hle : (2 * scale k) * v ≤ u * power k := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.le_of_lt hlo
  refine ⟨N₀, fun N hN => Nat.lt_of_le_of_lt ?_ (hN₀ N hN)⟩
  exact Nat.mul_le_mul_left q (tailCount_mono hv hle N)

/-- The count on [9/5,2) is eventually strictly above the rational cut p/q. -/
theorem eventually_gt {p q : Nat} (hp : 9 ^ q * 2 ^ p < 10 ^ q) :
    ∃ N₀, ∀ N, N₀ ≤ N → p * N < q * count N :=
  eventually_tail_gt (v := 5) (u := 9) (by decide) (by decide) (by decide) hp

/-- The count on [9/5,2) is eventually strictly below the rational cut p/q. -/
theorem eventually_lt {p q : Nat} (hp : 10 ^ q < 9 ^ q * 2 ^ p) :
    ∃ N₀, ∀ N, N₀ ≤ N → q * count N < p * N :=
  eventually_tail_lt (v := 5) (u := 9) (by decide) (by decide) (by decide) hp

/-- For any strict rational cut, the sign of the count comparison eventually stabilizes. -/
theorem eventually_comparisons {p q : Nat} (h : 9 ^ q * 2 ^ p ≠ 10 ^ q) :
    ∃ N₀, ∀ N, N₀ ≤ N →
      ((p * N < q * count N) ↔ 9 ^ q * 2 ^ p < 10 ^ q) ∧
      ((q * count N < p * N) ↔ 10 ^ q < 9 ^ q * 2 ^ p) := by
  rcases Nat.lt_or_gt_of_ne h with hl | hu
  · obtain ⟨N₀, hN₀⟩ := eventually_gt hl
    refine ⟨N₀, fun N hN => ?_⟩
    have h' := hN₀ N hN
    exact ⟨⟨fun _ => hl, fun _ => h'⟩,
      ⟨fun contra => False.elim (Nat.lt_asymm h' contra),
        fun contra => False.elim (Nat.lt_asymm hl contra)⟩⟩
  · obtain ⟨N₀, hN₀⟩ := eventually_lt hu
    refine ⟨N₀, fun N hN => ?_⟩
    have h' := hN₀ N hN
    exact ⟨⟨fun contra => False.elim (Nat.lt_asymm h' contra),
      fun contra => False.elim (Nat.lt_asymm hu contra)⟩,
      ⟨fun _ => hu, fun _ => h'⟩⟩

end Paper12.Rotation
