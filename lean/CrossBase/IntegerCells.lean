import Paper12.Digits

namespace CrossBase

open Paper12

/-- The half-open integer cell of a base-`a` prefix `w` after `k` digits. -/
def baseCell (a w k n : Nat) : Prop :=
  w * a^k ≤ n ∧ n < (w + 1) * a^k

/-- The input block whose base-`a` words have length `m+1`. -/
def inputBlock (a m n : Nat) : Prop :=
  a^m ≤ n ∧ n < a^(m+1)

/-- A positive base-`a` integer with exactly `h+1` digits. -/
def prefixWord (a h w : Nat) : Prop :=
  a^h ≤ w ∧ w < a^(h+1)

/-- The integer inequalities for `floor ((p/q) * n) = t`. -/
def rationalHit (p q t n : Nat) : Prop :=
  q * t ≤ p * n ∧ p * n < q * (t + 1)

/-- The natural-number representation of the rational-floor equation. -/
def rationalFloorHit (p q t n : Nat) : Prop :=
  p * n / q = t

/-- The value of the leading base-`a` prefix obtained after deleting `k` digits. -/
def prefixValue (a B k n : Nat) : Nat :=
  value B (digitsBase a (n / a^k))

/-- A positive base-`a` prefix is exactly a union of half-open integer cells. -/
theorem prefix_cell_iff {a w n : Nat} (ha : 2 ≤ a) (hw : 0 < w) :
    digitsBase a w <+: digitsBase a n ↔ ∃ k, baseCell a w k n := by
  simpa [baseCell] using (digits_prefix_iff (b := a) (a := w) (n := n) ha hw)

/-- Two cells belonging to one positive prefix cannot contain the same integer. -/
theorem prefix_cell_disjoint {a w n k l : Nat} (ha : 2 ≤ a) (hw : 0 < w)
    (hk : baseCell a w k n) (hl : baseCell a w l n) :
    k = l := by
  exact prefix_cell_unique (b := a) (a := w) (n := n) (k := k) (l := l)
    ha hw (by simpa [baseCell] using hk) (by simpa [baseCell] using hl)

/-- Distinct suffix lengths give disjoint cells for a positive prefix. -/
theorem positive_prefix_cells_disjoint {a w k l : Nat} (ha : 2 ≤ a) (hw : 0 < w)
    (hne : k ≠ l) : ∀ n, ¬(baseCell a w k n ∧ baseCell a w l n) := by
  intro n h
  exact hne (prefix_cell_disjoint ha hw h.1 h.2)

/-- A full prefix cell in input block `m` has suffix length `m-h`. -/
theorem full_prefix_cell_iff {a h m w n : Nat}
    (ha : 2 ≤ a) (hwpos : 0 < w) (hw : prefixWord a h w)
    (hm : h ≤ m) (hn : inputBlock a m n) :
    digitsBase a w <+: digitsBase a n ↔ baseCell a w (m - h) n := by
  constructor
  · intro hprefix
    obtain ⟨k, hk⟩ := (prefix_cell_iff ha hwpos).mp hprefix
    have hlow : a^(h + k) ≤ n := by
      calc
        a^(h + k) = a^h * a^k := by rw [Nat.pow_add]
        _ ≤ w * a^k := Nat.mul_le_mul_right _ hw.1
        _ ≤ n := hk.1
    have hwplus : w + 1 ≤ a^(h + 1) := Nat.succ_le_of_lt hw.2
    have hupp : n < a^((h + k) + 1) := by
      calc
        n < (w + 1) * a^k := hk.2
        _ ≤ a^(h + 1) * a^k := Nat.mul_le_mul_right _ hwplus
        _ = a^((h + 1) + k) := by rw [← Nat.pow_add]
        _ = a^((h + k) + 1) := by congr 1 <;> omega
    have hexp : h + k = m :=
      exponent_unique (b := a) (n := n) (j := h + k) (k := m)
        (by omega) ⟨hlow, hupp⟩ hn
    have hk' : k = m - h := by omega
    simpa [baseCell, hk'] using hk
  · intro hcell
    exact (prefix_cell_iff ha hwpos).mpr ⟨m - h, hcell⟩

/-- The prefix value is constant on a full base-`a` cell. -/
theorem prefix_value_eq_of_cell {a B w k n : Nat} (hcell : baseCell a w k n) :
    prefixValue a B k n = value B (digitsBase a w) := by
  unfold prefixValue
  exact congrArg (fun x => value B (digitsBase a x))
    (Nat.div_eq_of_lt_le hcell.1 hcell.2)

/-- A positive denominator turns the rational inequalities into natural division. -/
theorem rational_hit_iff_floor {p q t n : Nat} (hq : 0 < q) :
    rationalHit p q t n ↔ rationalFloorHit p q t n := by
  constructor
  · intro h
    exact Nat.div_eq_of_lt_le
      (by simpa [Nat.mul_comm] using h.1)
      (by simpa [Nat.mul_comm] using h.2)
  · intro h
    change p * n / q = t at h
    have hlo : t ≤ p * n / q := by
      rw [h]
      exact Nat.le_refl _
    have hhi : p * n / q < t + 1 := by
      rw [h]
      omega
    have hlo' := (Nat.le_div_iff_mul_le hq).mp hlo
    have hhi' := (Nat.div_lt_iff_lt_mul hq).mp hhi
    exact ⟨by simpa [Nat.mul_comm] using hlo', by simpa [Nat.mul_comm] using hhi'⟩

/-- Ceiling division, used only for the finite-cell endpoint proof. -/
def ceilDiv (x p : Nat) : Nat :=
  if x % p = 0 then x / p else x / p + 1

private theorem ceilDiv_lower {x p : Nat} (hp : 0 < p) :
    x ≤ p * ceilDiv x p := by
  unfold ceilDiv
  split
  next hzero =>
    have hdiv := Nat.div_add_mod x p
    rw [hzero] at hdiv
    omega
  next hnonzero =>
    have hdiv := Nat.div_add_mod x p
    have hmod := Nat.mod_lt x hp
    have hpos : 0 < x % p := Nat.pos_of_ne_zero hnonzero
    calc
      x = p * (x / p) + x % p := by omega
      _ ≤ p * (x / p) + p := Nat.add_le_add_left (Nat.le_of_lt hmod) _
      _ = p * (x / p + 1) := by rw [Nat.mul_succ]

private theorem ceilDiv_upper {x p : Nat} (hp : 0 < p) :
    p * ceilDiv x p < x + p := by
  unfold ceilDiv
  split
  next hzero =>
    have hdiv := Nat.div_add_mod x p
    rw [hzero] at hdiv
    omega
  next hnonzero =>
    have hdiv := Nat.div_add_mod x p
    have hpos : 0 < x % p := Nat.pos_of_ne_zero hnonzero
    have hmod := Nat.mod_lt x hp
    rw [Nat.mul_succ]
    omega

private theorem ceilDiv_le_of_le_mul {x p y : Nat} (hp : 0 < p)
    (hxy : x ≤ p * y) : ceilDiv x p ≤ y := by
  unfold ceilDiv
  split
  next hzero =>
    have hdiv := Nat.div_add_mod x p
    rw [hzero] at hdiv
    have hmul : p * (x / p) ≤ p * y := by
      calc
        p * (x / p) = x := by omega
        _ ≤ p * y := hxy
    exact Nat.le_of_mul_le_mul_left hmul hp
  next hnonzero =>
    have hdiv := Nat.div_add_mod x p
    have hpos : 0 < x % p := Nat.pos_of_ne_zero hnonzero
    by_cases hdy : x / p + 1 ≤ y
    · exact hdy
    · have hyd : y ≤ x / p := by omega
      have hpy : p * y ≤ p * (x / p) := Nat.mul_le_mul_left _ hyd
      have hdx : p * (x / p) < x := by omega
      exact False.elim ((Nat.not_lt_of_ge hxy)
        (Nat.lt_of_le_of_lt hpy hdx))

/-- Endpoint criterion for a rational multiplier in `(0,1]` on a finite cell.

The numerator and denominator encode `g = p/q`, with `0 < p ≤ q`. The
right-hand side uses the lower endpoint `L` and the last integer `U-1` of the
half-open input interval. -/
theorem rational_hit_in_interval_iff_endpoints {p q t L U : Nat}
    (hp : 0 < p) (hpq : p ≤ q) (hLU : L < U) (hU : 0 < U) :
    (∃ n, L ≤ n ∧ n < U ∧ rationalHit p q t n) ↔
      p * L < q * (t + 1) ∧ q * t ≤ p * (U - 1) := by
  constructor
  · rintro ⟨n, hL, hU', hhit⟩
    refine ⟨?_, ?_⟩
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p hL) hhit.2
    · have hnlast : n ≤ U - 1 := Nat.le_pred_of_lt hU'
      exact Nat.le_trans hhit.1 (Nat.mul_le_mul_left p hnlast)
  · rintro ⟨hleft, hright⟩
    let c := ceilDiv (q * t) p
    let n := max L c
    have hceil_low : q * t ≤ p * c := by
      exact ceilDiv_lower hp
    have hceil_high : p * c < q * t + p := by
      exact ceilDiv_upper hp
    have hc_last : c ≤ U - 1 := by
      exact ceilDiv_le_of_le_mul hp hright
    have hLlast : L ≤ U - 1 := Nat.le_pred_of_lt hLU
    have hnlast : n ≤ U - 1 := by
      exact (Nat.max_le).2 ⟨hLlast, hc_last⟩
    have hnU : n < U := by omega
    have hnL : L ≤ n := by
      exact Nat.le_max_left _ _
    have hlow : q * t ≤ p * n := by
      exact Nat.le_trans hceil_low (Nat.mul_le_mul_left p (Nat.le_max_right _ _))
    have hupper : p * n < q * (t + 1) := by
      by_cases hcL : c ≤ L
      · have hn_eq : n = L := by simp [n, Nat.max_eq_left hcL]
        rw [hn_eq]
        exact hleft
      · have hLc : L ≤ c := by omega
        have hn_eq : n = c := by simp [n, Nat.max_eq_right hLc]
        rw [hn_eq]
        calc
          p * c < q * t + p := hceil_high
          _ ≤ q * t + q := Nat.add_le_add_left hpq _
          _ = q * (t + 1) := by rw [Nat.mul_succ]
    exact ⟨n, hnL, hnU, hlow, hupper⟩

/-- The same endpoint criterion with the literal natural-number floor equation. -/
theorem floor_hit_in_interval_iff_endpoints {p q t L U : Nat}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) (hLU : L < U) (hU : 0 < U) :
    (∃ n, L ≤ n ∧ n < U ∧ rationalFloorHit p q t n) ↔
      p * L < q * (t + 1) ∧ q * t ≤ p * (U - 1) := by
  simpa only [rational_hit_iff_floor hq] using
    (rational_hit_in_interval_iff_endpoints hp hpq hLU hU)

/-- A full prefix cell lies inside its corresponding finite input block. -/
theorem cell_subset_input_block {a h m w n : Nat}
    (hw : prefixWord a h w) (hm : h ≤ m) (hcell : baseCell a w (m - h) n) :
    inputBlock a m n := by
  have hsum : h + (m - h) = m := by omega
  have hsum' : (h + 1) + (m - h) = m + 1 := by omega
  have hwplus : w + 1 ≤ a^(h + 1) := Nat.succ_le_of_lt hw.2
  refine ⟨?_, ?_⟩
  · calc
      a^m = a^(h + (m - h)) := by rw [hsum]
      _ = a^h * a^(m - h) := by rw [Nat.pow_add]
      _ ≤ w * a^(m - h) := Nat.mul_le_mul_right _ hw.1
      _ ≤ n := hcell.1
  · calc
      n < (w + 1) * a^(m - h) := hcell.2
      _ ≤ a^(h + 1) * a^(m - h) := Nat.mul_le_mul_right _ hwplus
      _ = a^((h + 1) + (m - h)) := by rw [← Nat.pow_add]
      _ = a^(m + 1) := by rw [hsum']

/-- Exact endpoint/cell criterion for `0 < p/q ≤ 1` in a finite input block. -/
theorem finite_input_cell_floor_hit_iff_endpoints
    {a h m w p q B : Nat} (ha : 2 ≤ a) (hwpos : 0 < w)
    (hw : prefixWord a h w) (hm : h ≤ m) (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≤ q) :
    (∃ n, inputBlock a m n ∧ baseCell a w (m - h) n ∧
      rationalFloorHit p q (value B (digitsBase a w)) n) ↔
      p * (w * a^(m - h)) < q * (value B (digitsBase a w) + 1) ∧
        q * value B (digitsBase a w) ≤
          p * ((w + 1) * a^(m - h) - 1) := by
  have hpow : 0 < a^(m - h) := Nat.pow_pos (by omega)
  have hL_lt_U : w * a^(m - h) < (w + 1) * a^(m - h) := by
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpow
  have hU_pos : 0 < (w + 1) * a^(m - h) := by
    exact Nat.mul_pos (by omega) hpow
  have hcell :=
    floor_hit_in_interval_iff_endpoints hp hq hpq hL_lt_U hU_pos
      (t := value B (digitsBase a w))
      (L := w * a^(m - h)) (U := (w + 1) * a^(m - h))
  constructor
  · rintro ⟨n, hnblock, hcell', hhit⟩
    exact hcell.mp ⟨n, hcell'.1, hcell'.2, hhit⟩
  · intro hendpoints
    obtain ⟨n, hL, hU, hhit⟩ := hcell.mpr hendpoints
    have hcell' : baseCell a w (m - h) n := ⟨hL, hU⟩
    exact ⟨n, cell_subset_input_block hw hm hcell', hcell', hhit⟩

end CrossBase
