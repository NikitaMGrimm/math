import Paper12.Digits

namespace Paper12

/-- The decimal integer obtained by reading the binary digits of `n` as decimal digits. -/
def binaryDecimalValue (n : Nat) : Nat := value 10 (digitsBase 2 n)

private theorem replicate_append_zero (m : Nat) :
    List.replicate m 0 ++ [0] = 0 :: List.replicate m 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

private theorem digits_pow_two (m : Nat) :
    digitsBase 2 (2^m) = 1 :: List.replicate m 0 := by
  induction m with
  | zero => simp [digitsBase]
  | succ m ih =>
    cases m with
    | zero => simp [digitsBase]
    | succ m =>
      rw [Nat.pow_succ]
      have hn : ¬ 2 ^ (m + 1 + 1) < 2 := by
        have hp : 2^1 ≤ 2 ^ (m + 1 + 1) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using hp
      have hn' : ¬ 2 ^ (m + 1) * 2 < 2 := by
        simpa [Nat.pow_succ] using hn
      rw [digitsBase, dif_pos (by decide : 2 ≤ (2:Nat)), dif_neg hn']
      have hdiv : 2 ^ (m + 1) * 2 / 2 = 2 ^ (m + 1) :=
        Nat.mul_div_left _ (by decide)
      have hmod : 2 ^ (m + 1) * 2 % 2 = 0 := Nat.mul_mod_left _ _
      rw [hdiv, hmod, ih, List.replicate_succ]
      simp [List.replicate_succ, Nat.add_assoc, replicate_append_zero]

private theorem value_replicate_zero (b m : Nat) :
    value b (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [List.replicate_succ, value] using ih

theorem binaryDecimalValue_pow_two (m : Nat) :
    binaryDecimalValue (2^m) = 10^m := by
  simp [binaryDecimalValue, digits_pow_two, value, value_replicate_zero]

private theorem pow_four_mul (m : Nat) :
    2^(4*m) = 2^m * 8^m := by
  calc
    2^(4*m) = (2^4)^m := Nat.pow_mul 2 4 m
    _ = 16^m := by rw [show 2^4 = 16 by decide]
    _ = (2*8)^m := by rw [show (16:Nat) = 2*8 by decide]
    _ = 2^m * 8^m := Nat.mul_pow 2 8 m

private theorem ten_add (m k : Nat) :
    10^(m+k) = 2^m * (5^m * 10^k) := by
  rw [Nat.pow_add, show (10:Nat)^m = 2^m * 5^m by
    rw [show (10:Nat) = 2*5 by decide, Nat.mul_pow]]
  ac_rfl

private theorem lower_scaled {m k : Nat}
    (hlo : 10^(m+k) ≤ 2^(4*m)) :
    5^m * 10^k ≤ 8^m := by
  apply Nat.le_of_mul_le_mul_left (c := 2^m) ?_ (Nat.pow_pos (by decide : 0 < 2))
  calc
    2^m * (5^m * 10^k) = 10^(m+k) := (ten_add m k).symm
    _ ≤ 2^(4*m) := hlo
    _ = 2^m * 8^m := pow_four_mul m

private theorem five_dvd_mul_eight_iff (a : Nat) : 5 ∣ 8 * a ↔ 5 ∣ a := by
  constructor
  · intro h
    have hm : (8 * a) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [Nat.mul_mod, show 8 % 5 = 3 by decide] at hm
    have ha : a % 5 < 5 := Nat.mod_lt _ (by decide)
    have hz : a % 5 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hz
  · intro h
    rcases h with ⟨c, hc⟩
    refine ⟨8 * c, ?_⟩
    rw [hc]
    ac_rfl

private theorem five_not_dvd_eight_pow (m : Nat) : ¬ 5 ∣ 8^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    intro h
    have h' : 5 ∣ 8 * 8^m := by simpa [Nat.mul_comm] using h
    exact ih ((five_dvd_mul_eight_iff (8^m)).mp h')

private theorem four_mul_lt_of_lower {m k : Nat} (hm : 0 < m)
    (h : 5^m * 10^k ≤ 8^m) : 4*k < m := by
  apply Nat.lt_of_not_ge
  intro hmk
  have hp := Nat.pow_le_pow_left h 4
  have hpow : 5^(4*m) * 10^(4*k) ≤ 8^(4*m) := by
    simpa [Nat.mul_pow, Nat.pow_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hp
  have h10 : 10^m ≤ 10^(4*k) := Nat.pow_le_pow_right (by decide : 0 < 10) hmk
  have hprod : 5^(4*m) * 10^m ≤ 8^(4*m) :=
    Nat.le_trans (Nat.mul_le_mul_left _ h10) hpow
  have hnum0 : (5^4 * 10)^m ≤ (8^4)^m := by
    calc
      (5^4 * 10)^m = 5^(4*m) * 10^m := by
        rw [Nat.mul_pow, Nat.pow_mul]
      _ ≤ 8^(4*m) := hprod
      _ = (8^4)^m := Nat.pow_mul 8 4 m
  have hnum : 6250^m ≤ 4096^m := by
    simpa only [show (5^4 * 10 : Nat) = 6250 by decide,
      show (8^4 : Nat) = 4096 by decide] using hnum0
  have hstrict : 4096^m < 6250^m := Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt hm)
  omega

private theorem ten_pow_lt_two_pow_of_four_mul_lt {m k : Nat}
    (h : 4*k < m) : 10^k < 2^m := by
  have hbase : 10^k ≤ 16^k := Nat.pow_le_pow_left (by decide) k
  have hpow : 16^k = 2^(4*k) := by
    rw [show (16:Nat) = 2^4 by decide, ← Nat.pow_mul]
  rw [hpow] at hbase
  exact Nat.lt_of_le_of_lt hbase (Nat.pow_lt_pow_right (by decide : 1 < 2) h)

/-- A lower cell endpoint and a strict upper endpoint force equality when the
remaining tail is smaller than the scaling factor. -/
theorem prefix_cell_endpoint_eq {q a b k : Nat}
    (hba : b ≤ a)
    (hupper : 2^q * a < 2^q * b + 10^k)
    (hsmall : 10^k < 2^q) : a = b := by
  have hgap : 2^q * (a - b) < 10^k := by
    rw [Nat.mul_sub_left_distrib]
    have hprod : 2^q * b ≤ 2^q * a := Nat.mul_le_mul_left _ hba
    omega
  have hgap_le : 2^q * (a - b) < 2^q :=
    Nat.lt_of_lt_of_le hgap (Nat.le_of_lt hsmall)
  have hgap_lt_one : a - b < 1 :=
    Nat.lt_of_mul_lt_mul_left (by simpa using hgap_le)
  have hz : a - b = 0 := Nat.lt_one_iff.mp hgap_lt_one
  exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hz) hba

private theorem upper_gap_zero {m k : Nat} (hfour : 4*k < m)
    (hlo : 10^(m+k) ≤ 2^(4*m))
    (hhi : 2^(4*m) < (10^m + 1) * 10^k) :
    8^m - 5^m * 10^k = 0 := by
  have hscaled := lower_scaled hlo
  have hsmall : 10^k < 2^m := ten_pow_lt_two_pow_of_four_mul_lt hfour
  have hdecomp : 2^(4*m) = 2^m * 8^m := pow_four_mul m
  have hterm : (10^m + 1) * 10^k = 2^m * (5^m * 10^k) + 10^k := by
    calc
      (10^m + 1) * 10^k = 10^m * 10^k + 10^k := by
        rw [Nat.add_mul, Nat.one_mul]
      _ = (2^m * 5^m) * 10^k + 10^k := by
        rw [show (10:Nat)^m = 2^m * 5^m by
          rw [show (10:Nat) = 2*5 by decide, Nat.mul_pow]]
      _ = 2^m * (5^m * 10^k) + 10^k := by ac_rfl
  have hupper : 2^m * 8^m < 2^m * (5^m * 10^k) + 10^k := by
    calc
      2^m * 8^m = 2^(4*m) := hdecomp.symm
      _ < (10^m + 1) * 10^k := hhi
      _ = 2^m * (5^m * 10^k) + 10^k := hterm
  have heq := prefix_cell_endpoint_eq hscaled hupper hsmall
  simp [heq]

/-- The exact endpoint interval for a decimal prefix `10^m` is empty at
`2^(4*m)` for every positive `m`. The strict upper endpoint is included. -/
theorem no_power_two_n4_prefix_interval {m : Nat} (hm : 0 < m) :
    ¬ ∃ k, 10^(m+k) ≤ 2^(4*m) ∧
      2^(4*m) < (10^m + 1) * 10^k := by
  rintro ⟨k, hlo, hhi⟩
  have hscaled := lower_scaled hlo
  have hfour := four_mul_lt_of_lower hm hscaled
  have hzero := upper_gap_zero hfour hlo hhi
  have heq : 8^m = 5^m * 10^k :=
    Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hzero) hscaled
  have hfive : 5 ∣ 5^m := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    refine ⟨5^q, ?_⟩
    rw [hq, Nat.pow_succ]
    ac_rfl
  have hfiveprod : 5 ∣ 5^m * 10^k := by
    rcases hfive with ⟨c, hc⟩
    refine ⟨c * 10^k, ?_⟩
    rw [hc]
    ac_rfl
  have hdvd : 5 ∣ 8^m := by simpa [heq] using hfiveprod
  exact five_not_dvd_eight_pow m hdvd

/-- No positive power of two has its binary word as a prefix of the decimal
word of its fourth power. This is equivalent to the interval theorem above. -/
theorem power_two_binary_word_no_prefix {m : Nat} (hm : 0 < m) :
    ¬ digitsBase 10 (binaryDecimalValue (2^m)) <+: digitsBase 10 (2^(4*m)) := by
  intro hprefix
  have hprefix' : digitsBase 10 (10^m) <+: digitsBase 10 (2^(4*m)) := by
    simpa [binaryDecimalValue_pow_two] using hprefix
  obtain ⟨k, hlo, hhi⟩ :=
    (digits_prefix_iff (by decide : 2 ≤ 10) (Nat.pow_pos (by decide : 0 < 10))).mp hprefix'
  have hlo' : 10^(m+k) ≤ 2^(4*m) := by
    simpa [Nat.pow_add] using hlo
  exact no_power_two_n4_prefix_interval hm ⟨k, hlo', hhi⟩


private theorem digits_mul_two_append_zero {n : Nat} (hn : 0 < n) :
    digitsBase 2 (n * 2) = digitsBase 2 n ++ [0] := by
  have hnot : ¬ n * 2 < 2 := by omega
  rw [digitsBase, dif_pos (by decide : 2 ≤ (2:Nat)), dif_neg hnot]
  have hdiv : n * 2 / 2 = n := Nat.mul_div_left _ (by decide)
  have hmod : n * 2 % 2 = 0 := Nat.mul_mod_left _ _
  rw [hdiv, hmod]

theorem binaryDecimalValue_shift {E t : Nat} (hE : 0 < E) :
    binaryDecimalValue (E * 2^t) = binaryDecimalValue E * 10^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hEt : 0 < E * 2^t := Nat.mul_pos hE (Nat.pow_pos (by decide))
    rw [Nat.pow_succ]
    rw [show E * (2^t * 2) = (E * 2^t) * 2 by ac_rfl]
    rw [binaryDecimalValue, digits_mul_two_append_zero hEt, value_append]
    simp only [List.length_cons, List.length_nil, Nat.pow_one, value, Nat.zero_mul,
      Nat.zero_add, Nat.add_zero, Nat.mul_one]
    change binaryDecimalValue (E * 2^t) * 10 = _
    rw [ih]
    rw [Nat.pow_succ]
    ac_rfl

private theorem sparse_growth_at (E : Nat) :
    E^4 * 8^(4 * E^4) < 10^(4 * E^4) := by
  have hbase : E^4 < 2^(E^4) := Nat.lt_pow_self (n := E^4) (a := 2) (by decide)
  have hmul : E^4 * (8^4)^E^4 < 2^(E^4) * (8^4)^E^4 :=
    Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (by decide))
  have hpow : 2^(E^4) * (8^4)^E^4 ≤ (10^4)^E^4 := by
    calc
      2^(E^4) * (8^4)^E^4 = (2 * 8^4)^E^4 := by rw [Nat.mul_pow]
      _ ≤ (10^4)^E^4 := Nat.pow_le_pow_left (by decide) _
  have hchain : E^4 * (8^4)^E^4 < (10^4)^E^4 :=
    Nat.lt_of_lt_of_le hmul hpow
  simpa only [Nat.pow_mul] using hchain

private theorem sparse_growth {E : Nat} {t : Nat}
    (ht : 4 * E^4 ≤ t) : E^4 * 8^t < 10^t := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le ht
  subst t
  have hstart := sparse_growth_at E
  have hmul := Nat.mul_lt_mul_of_pos_right hstart
    (Nat.pow_pos (a := 8) (n := q) (by decide : 0 < 8))
  calc
    E^4 * 8^(4 * E^4 + q) = (E^4 * 8^(4 * E^4)) * 8^q := by
      rw [Nat.pow_add, Nat.mul_assoc]
    _ < 10^(4 * E^4) * 8^q := hmul
    _ ≤ 10^(4 * E^4) * 10^q :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) q)
    _ = 10^(4 * E^4 + q) := by rw [Nat.pow_add]

private theorem sparse_lower_scaled {E A t k : Nat}
    (hlo : A * 10^t * 10^k ≤ E^4 * 2^(4*t)) :
    A * 5^t * 10^k ≤ E^4 * 8^t := by
  apply Nat.le_of_mul_le_mul_left (c := 2^t) ?_ (Nat.pow_pos (by decide : 0 < 2))
  calc
    2^t * (A * 5^t * 10^k) = A * 10^t * 10^k := by
      rw [show (10:Nat)^t = 2^t * 5^t by
        rw [show (10:Nat) = 2*5 by decide, Nat.mul_pow]]
      ac_rfl
    _ ≤ E^4 * 2^(4*t) := hlo
    _ = 2^t * (E^4 * 8^t) := by
      rw [pow_four_mul]
      ac_rfl

private theorem sparse_upper_gap_zero {E A t k : Nat} (hsmall : 10^k < 2^t)
    (hlo : A * 10^t * 10^k ≤ E^4 * 2^(4*t))
    (hhi : E^4 * 2^(4*t) < (A * 10^t + 1) * 10^k) :
    E^4 * 8^t - A * 5^t * 10^k = 0 := by
  have hscaled := sparse_lower_scaled hlo
  have hdecomp : E^4 * 2^(4*t) = 2^t * (E^4 * 8^t) := by
    rw [pow_four_mul]
    ac_rfl
  have hterm : (A * 10^t + 1) * 10^k =
      2^t * (A * 5^t * 10^k) + 10^k := by
    calc
      (A * 10^t + 1) * 10^k = A * 10^t * 10^k + 10^k := by
        rw [Nat.add_mul, Nat.one_mul]
      _ = 2^t * (A * 5^t * 10^k) + 10^k := by
        rw [show (10:Nat)^t = 2^t * 5^t by
          rw [show (10:Nat) = 2*5 by decide, Nat.mul_pow]]
        ac_rfl
  have hupper : 2^t * (E^4 * 8^t) <
      2^t * (A * 5^t * 10^k) + 10^k := by
    calc
      2^t * (E^4 * 8^t) = E^4 * 2^(4*t) := hdecomp.symm
      _ < (A * 10^t + 1) * 10^k := hhi
      _ = 2^t * (A * 5^t * 10^k) + 10^k := hterm
  have heq := prefix_cell_endpoint_eq hscaled hupper hsmall
  simp [heq]

private theorem five_dvd_mul_eight_pow_iff (t a : Nat) :
    5 ∣ a * 8^t ↔ 5 ∣ a := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ]
    have hform : a * (8^t * 8) = 8 * (a * 8^t) := by ac_rfl
    rw [hform, five_dvd_mul_eight_iff, ih]

private theorem five_pow_dvd_mul_eight_cancel {t a : Nat} :
    5^t ∣ 8 * a → 5^t ∣ a := by
  induction t generalizing a with
  | zero =>
    intro _
    simp
  | succ t ih =>
    intro h
    have hpdiv : 5 ∣ 5^(t+1) := by
      refine ⟨5^t, ?_⟩
      rw [Nat.pow_succ]
      ac_rfl
    have hfive : 5 ∣ 8*a := Nat.dvd_trans hpdiv h
    have h5a : 5 ∣ a := (five_dvd_mul_eight_iff a).mp hfive
    rcases h5a with ⟨b, hb⟩
    have hcancel : 5^t ∣ 8*b := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      apply Nat.mul_left_cancel (n := 5) (m := 8*b) (k := 5^t*q) (by decide)
      calc
        5 * (8*b) = 8 * a := by rw [hb]; ac_rfl
        _ = 5^(t+1)*q := hq
        _ = 5 * (5^t*q) := by rw [Nat.pow_succ]; ac_rfl
    rcases ih hcancel with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hb, hc, Nat.pow_succ]
    ac_rfl

private theorem five_pow_dvd_mul_eight_pow_cancel {t x : Nat} :
    5^t ∣ x * 8^t → 5^t ∣ x := by
  induction t generalizing x with
  | zero =>
    intro _
    simp
  | succ t ih =>
    intro h
    have hpdiv : 5 ∣ 5^(t+1) := by
      refine ⟨5^t, ?_⟩
      rw [Nat.pow_succ]
      ac_rfl
    have hfive : 5 ∣ x * 8^(t+1) := Nat.dvd_trans hpdiv h
    have hx : 5 ∣ x :=
      (five_dvd_mul_eight_pow_iff (t + 1) x).mp hfive
    rcases hx with ⟨y, hy⟩
    have hcancel : 5^t ∣ y * 8^(t+1) := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      apply Nat.mul_left_cancel (n := 5) (m := y * 8^(t+1)) (k := 5^t*q) (by decide)
      calc
        5 * (y * 8^(t+1)) = x * 8^(t+1) := by rw [hy]; ac_rfl
        _ = 5^(t+1)*q := hq
        _ = 5 * (5^t*q) := by rw [Nat.pow_succ]; ac_rfl
    have hcancel' : 5^t ∣ 8 * (y * 8^t) := by
      simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcancel
    have hy' : 5^t ∣ y * 8^t := five_pow_dvd_mul_eight_cancel hcancel'
    rcases ih hy' with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hy, hc, Nat.pow_succ]
    ac_rfl

/-- If `A` is a fixed positive decimalized binary word, the interval for the
prefix `A * 10^t` in `(E * 2^t)^4` is empty for all sufficiently large `t`.
The wrapper below supplies `A = binaryDecimalValue E`. -/
theorem fixed_sparse_zero_tail_eventually_no_hit {E A : Nat}
    (hE : 0 < E) (hA : 0 < A) :
    ∃ T, ∀ t, T ≤ t →
      ¬ ∃ k, A * 10^t * 10^k ≤ E^4 * 2^(4*t) ∧
        E^4 * 2^(4*t) < (A * 10^t + 1) * 10^k := by
  refine ⟨4 * E^4, ?_⟩
  intro t ht
  rintro ⟨k, hlo, hhi⟩
  have hscaled := sparse_lower_scaled hlo
  have hsmall : 10^k < 2^t := by
    apply Nat.lt_of_not_ge
    intro hnot
    have hten : 10^t = 5^t * 2^t := by
      rw [show (10:Nat) = 5*2 by decide, Nat.mul_pow]
    have hfirst : 10^t ≤ A * 5^t * 10^k := by
      calc
        10^t = 5^t * 2^t := hten
        _ ≤ 5^t * 10^k := Nat.mul_le_mul_left _ hnot
        _ ≤ A * (5^t * 10^k) := by
          have hA' : 1 ≤ A := by omega
          simpa using Nat.mul_le_mul_right (5^t * 10^k) hA'
        _ = A * 5^t * 10^k := by ac_rfl
    have hgrowth : E^4 * 8^t < 10^t := sparse_growth ht
    have hfirst' : 10^t ≤ E^4 * 8^t := Nat.le_trans hfirst hscaled
    omega
  have hzero := sparse_upper_gap_zero hsmall hlo hhi
  have heq : E^4 * 8^t = A * 5^t * 10^k :=
    Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hzero) hscaled
  have hdivprod : 5^t ∣ E^4 * 8^t := by
    rw [heq]
    refine ⟨A * 10^k, ?_⟩
    ac_rfl
  have hdivE : 5^t ∣ E^4 := five_pow_dvd_mul_eight_pow_cancel hdivprod
  have hEt : E^4 ≤ t := by omega
  have hEpow : E^4 < 5^(E^4) := Nat.lt_pow_self (n := E^4) (a := 5) (by decide)
  have h5pow : 5^(E^4) ≤ 5^t := Nat.pow_le_pow_right (by decide) hEt
  have h5gt : E^4 < 5^t := Nat.lt_of_lt_of_le hEpow h5pow
  have hdivle : 5^t ≤ E^4 := Nat.le_of_dvd (by
    have : 0 < E^4 := Nat.pow_pos hE
    omega) hdivE
  omega

private theorem binaryDecimalValue_pos {E : Nat} (hE : 0 < E) :
    0 < binaryDecimalValue E := by
  obtain ⟨d, ds, hd, hp⟩ := digits_head (by decide : 2 ≤ 2) hE
  have hbits := digits_valid (by decide : 2 ≤ 2) E
  have hvalid : Valid 10 (d :: ds) := by
    intro a ha
    exact Nat.lt_trans (hbits a (by simpa [hd] using ha)) (by decide)
  have hbound := cons_bounds (by decide : 2 ≤ 10) hp hvalid
  rw [binaryDecimalValue, hd]
  exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hbound.1

private theorem sparse_n4_expand (E t : Nat) :
    (E * 2^t)^4 = E^4 * 2^(4*t) := by
  calc
    (E * 2^t)^4 = E^4 * (2^t)^4 := Nat.mul_pow E (2^t) 4
    _ = E^4 * 2^(t*4) := by rw [← Nat.pow_mul]
    _ = E^4 * 2^(4*t) := by congr 2 <;> omega

/-- A finite support sum is the exact sum of the indicated radix powers. -/
def sparsePowerSum (b : Nat) : List Nat → Nat
  | [] => 0
  | e :: es => b^e + sparsePowerSum b es

private theorem sparsePowerSum_shift (b : Nat) (es : List Nat) (t : Nat) :
    sparsePowerSum b (es.map (fun e => e + t)) = sparsePowerSum b es * b^t := by
  induction es with
  | nil => simp [sparsePowerSum]
  | cons e es ih =>
    simp only [List.map_cons, sparsePowerSum]
    rw [Nat.pow_add, ih, Nat.add_mul]

private theorem sparsePowerSum_pos {b e : Nat} {es : List Nat} (hb : 0 < b) :
    0 < sparsePowerSum b (e :: es) := by
  have hp : 0 < b^e := Nat.pow_pos hb
  simp only [sparsePowerSum]
  omega

/-- A distinct nonempty offset list describes a fixed support shape. After a
common shift, its support size stays fixed, and the exact prefix cell is
eventually empty. -/
theorem fixed_support_shift_eventually_no_hit
    (es : List Nat) (_hNodup : es.Nodup) (hne : es ≠ []) :
    ∃ T, ∀ t, T ≤ t →
      ¬ ∃ k,
        sparsePowerSum 10 (es.map (fun e => e + t)) * 10^k ≤
            (sparsePowerSum 2 (es.map (fun e => e + t)))^4 ∧
          (sparsePowerSum 2 (es.map (fun e => e + t)))^4 <
            (sparsePowerSum 10 (es.map (fun e => e + t)) + 1) * 10^k := by
  cases es with
  | nil => simp at hne
  | cons e es =>
    have hE : 0 < sparsePowerSum 2 (e :: es) := sparsePowerSum_pos (by decide)
    have hA : 0 < sparsePowerSum 10 (e :: es) := sparsePowerSum_pos (by decide)
    obtain ⟨T, hT⟩ := fixed_sparse_zero_tail_eventually_no_hit hE hA
    refine ⟨T, ?_⟩
    intro t ht
    intro h
    apply hT t ht
    rw [sparsePowerSum_shift, sparsePowerSum_shift] at h
    rw [sparse_n4_expand] at h
    exact h

/-- Every fixed binary word followed by a zero tail gives only finitely many
fourth-power prefix hits. Here the prefix is the actual decimal reading of
that binary word. -/
theorem fixed_sparse_zero_tail_eventually_no_prefix {E : Nat} (hE : 0 < E) :
    ∃ T, ∀ t, T ≤ t →
      ¬ digitsBase 10 (binaryDecimalValue (E * 2^t)) <+:
        digitsBase 10 ((E * 2^t)^4) := by
  have hA : 0 < binaryDecimalValue E := binaryDecimalValue_pos hE
  obtain ⟨T, hT⟩ := fixed_sparse_zero_tail_eventually_no_hit hE hA
  refine ⟨T, ?_⟩
  intro t ht hprefix
  obtain ⟨k, hlo, hhi⟩ :=
    (digits_prefix_iff (by decide : 2 ≤ 10)
      (by rw [binaryDecimalValue_shift hE]; exact Nat.mul_pos hA (Nat.pow_pos (by decide)))).mp hprefix
  apply hT t ht
  rw [binaryDecimalValue_shift hE] at hlo hhi
  rw [sparse_n4_expand] at hlo hhi
  exact ⟨k, hlo, hhi⟩

end Paper12
