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

/-- The `T_r(n)` value obtained by reading the first `r` base-`a` digits of
`n` in base `B`. -/
def prefixValueAt (a B r n : Nat) : Nat :=
  value B ((digitsBase a n).take r)

/-- A hit with output base `a^ell` and integer multiplier `a^s`. -/
def dependentHit (a ell s m h n : Nat) : Prop :=
  inputBlock a m n ∧ h ≤ m ∧
    rationalFloorHit (a^s) 1 (prefixValue a (a^ell) (m - h) n) n

private theorem value_replicate_zero (b k : Nat) :
    value b (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [value]
  | succ k ih => simp [List.replicate, value, ih]

private theorem value_zero_iff_replicate_zero {b : Nat} (hb : 0 < b)
    {ds : List Nat} (hv : Valid b ds) :
    value b ds = 0 ↔ ds = List.replicate ds.length 0 := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    have hv' : Valid b ds := by
      intro e he
      exact hv e (List.mem_cons_of_mem _ he)
    constructor
    · intro hzero
      have hsum : d * b^ds.length + value b ds = 0 := by
        simpa [value] using hzero
      have htail : value b ds = 0 := Nat.eq_zero_of_add_eq_zero_left hsum
      have hprod : d * b^ds.length = 0 := Nat.eq_zero_of_add_eq_zero_right hsum
      have hdigit : d = 0 :=
        (Nat.mul_eq_zero.mp hprod).resolve_right (Nat.ne_of_gt (Nat.pow_pos hb))
      have htail' := (ih hv').mp htail
      calc
        d :: ds = 0 :: List.replicate ds.length 0 := by
          rw [hdigit]
          exact congrArg (fun tail => 0 :: tail) htail'
        _ = List.replicate (ds.length + 1) 0 := by rw [List.replicate_succ]
        _ = List.replicate (d :: ds).length 0 := by
          rw [hdigit]
          simp
    · intro hrep
      rw [hrep]
      exact value_replicate_zero b _

/-- The appended block has exactly the power-multiplier behavior of a zero
block. Positivity and validity make its value smaller than the next power,
which forces the integer factor to be exact. -/
theorem value_append_power_iff {B j n : Nat} {xs ys : List Nat}
    (hB : 0 < B) (hvalid : Valid B ys) (hys : ys.length = j) :
    value B (xs ++ ys) = B^j * n ↔
      value B xs = n ∧ ys = List.replicate j 0 := by
  have hyslt : value B ys < B^j := by
    have hlt := value_lt hB hvalid
    simpa [hys] using hlt
  constructor
  · intro heq
    have hrel : value B xs * B^j + value B ys = B^j * n := by
      calc
        value B xs * B^j + value B ys = value B (xs ++ ys) := by
          rw [value_append, hys]
        _ = B^j * n := heq
    have hle_mul : value B xs * B^j ≤ n * B^j := by
      calc
        value B xs * B^j ≤ value B xs * B^j + value B ys :=
          Nat.le_add_right _ _
        _ = B^j * n := hrel
        _ = n * B^j := by ac_rfl
    have hle : value B xs ≤ n :=
      Nat.le_of_mul_le_mul_right hle_mul (Nat.pow_pos hB)
    have hrel' : n * B^j = value B xs * B^j + value B ys := by
      calc
        n * B^j = B^j * n := by ac_rfl
        _ = value B xs * B^j + value B ys := hrel.symm
    have hdiff : (n - value B xs) * B^j = value B ys := by
      calc
        (n - value B xs) * B^j = n * B^j - value B xs * B^j := by
          rw [Nat.sub_mul]
        _ = (value B xs * B^j + value B ys) - value B xs * B^j := by
          rw [hrel']
        _ = value B ys := Nat.add_sub_cancel_left _ _
    have hdiffzero : n - value B xs = 0 := by
      by_cases hzero : n - value B xs = 0
      · exact hzero
      · have hpos : 0 < n - value B xs := Nat.pos_of_ne_zero hzero
        have hp_le : B^j ≤ (n - value B xs) * B^j := by
          calc
            B^j = 1 * B^j := by simp
            _ ≤ (n - value B xs) * B^j :=
              Nat.mul_le_mul_right _ (by omega)
        omega
    have hxn : value B xs = n := by omega
    have hyzero : value B ys = 0 := by
      rw [← hdiff, hdiffzero]
      simp
    have hyszero := (value_zero_iff_replicate_zero hB hvalid).mp hyzero
    exact ⟨hxn, by simpa [hys] using hyszero⟩
  · rintro ⟨hxn, hyszero⟩
    calc
      value B (xs ++ ys) = value B xs * B^ys.length + value B ys :=
        value_append B xs ys
      _ = value B xs * B^j := by
        rw [hys, hyszero, value_replicate_zero]
        simp
      _ = B^j * n := by rw [hxn]; ac_rfl

/-- A power multiplier reaches a longer copied prefix exactly when the
shorter prefix already equals the input integer and the intervening digits
are zero. -/
theorem prefix_value_power_iff {a B r j n : Nat}
    (ha : 2 ≤ a) (hBa : a ≤ B)
    (hwidth : r + j ≤ (digitsBase a n).length) :
    prefixValueAt a B (r + j) n = B^j * n ↔
      prefixValueAt a B r n = n ∧
        ((digitsBase a n).drop r).take j = List.replicate j 0 := by
  let ds := digitsBase a n
  let xs := ds.take r
  let ys := (ds.drop r).take j
  have hvalidA : Valid a ds := by
    exact digits_valid ha n
  have hvalidB : Valid B ds := by
    intro d hd
    exact Nat.lt_of_lt_of_le (hvalidA d hd) hBa
  have hjle : j ≤ (ds.drop r).length := by
    simp [ds, List.length_drop]
    omega
  have hyslen : ys.length = j := by
    dsimp [ys]
    rw [List.length_take, Nat.min_eq_left hjle]
  have hvalidY : Valid B ys := by
    intro d hd
    exact hvalidB d (List.mem_of_mem_drop (List.mem_of_mem_take hd))
  have htake : ds.take (r + j) = xs ++ ys := by
    exact List.take_add
  have hlist := value_append_power_iff (B := B) (j := j) (n := n)
    (xs := xs) (ys := ys) (by omega) hvalidY hyslen
  simpa [prefixValueAt, ds, xs, ys, htake] using hlist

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

/-- Quotienting an input block by its suffix scale gives its full prefix cell. -/
theorem input_block_prefix_cell {a h m n : Nat} (ha : 2 ≤ a) (hm : h ≤ m)
    (hn : inputBlock a m n) :
    prefixWord a h (n / a^(m - h)) ∧ baseCell a (n / a^(m - h)) (m - h) n := by
  have hpow : 0 < a^(m - h) := Nat.pow_pos (by omega)
  have hsum : h + (m - h) = m := by omega
  have hsum' : (h + 1) + (m - h) = m + 1 := by omega
  have hcell : baseCell a (n / a^(m - h)) (m - h) n := by
    refine ⟨Nat.div_mul_le_self n (a^(m - h)), ?_⟩
    exact (Nat.div_lt_iff_lt_mul hpow).mp (Nat.lt_succ_self (n / a^(m - h)))
  have hwlo : a^h ≤ n / a^(m - h) := by
    apply (Nat.le_div_iff_mul_le hpow).2
    calc
      a^h * a^(m - h) = a^m := by rw [← Nat.pow_add, hsum]
      _ ≤ n := hn.1
  have hwlt : n / a^(m - h) < a^(h + 1) := by
    apply (Nat.div_lt_iff_lt_mul hpow).2
    calc
      n < a^(m + 1) := hn.2
      _ = a^((h + 1) + (m - h)) := by rw [hsum']
      _ = a^(h + 1) * a^(m - h) := by rw [Nat.pow_add]
  exact ⟨⟨hwlo, hwlt⟩, hcell⟩

/-- The prefix value is constant on a full base-`a` cell. -/
theorem prefix_value_eq_of_cell {a B w k n : Nat} (hcell : baseCell a w k n) :
    prefixValue a B k n = value B (digitsBase a w) := by
  unfold prefixValue
  exact congrArg (fun x => value B (digitsBase a x))
    (Nat.div_eq_of_lt_le hcell.1 hcell.2)

/-- The canonical base-`a` word of a number in block `m` has length `m+1`. -/
theorem digits_length_of_block {a m n : Nat} (ha : 2 ≤ a)
    (hn : inputBlock a m n) :
    (digitsBase a n).length = m + 1 := by
  have hnpos : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hn.1
  obtain ⟨d, ds, hd, hdpos⟩ := digits_head ha hnpos
  have hv := digits_valid ha n
  have he := digits_value ha n
  rw [hd] at hv he
  have hb := cons_bounds ha hdpos hv
  rw [he] at hb
  have hlen : ds.length = m :=
    exponent_unique (b := a) (n := n) (j := ds.length) (k := m)
      (by omega) hb hn
  rw [hd]
  simp [hlen]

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

/-- A dependent-radix prefix value has base-`a` exponent exactly `ell*h`. -/
theorem dependent_target_bounds {a ell h w : Nat} (ha : 2 ≤ a) (hell : 2 ≤ ell)
    (hw : prefixWord a h w) :
    a^(ell * h) ≤ value (a^ell) (digitsBase a w) ∧
      value (a^ell) (digitsBase a w) < a^(ell * h + 1) := by
  have hwpos : 0 < w := by
    exact Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hw.1
  have hpowell : a ≤ a^ell := by
    calc
      a = a^1 := by simp
      _ ≤ a^ell := Nat.pow_le_pow_right (by omega) (by omega)
  have hbase : 2 ≤ a^ell := Nat.le_trans ha hpowell
  obtain ⟨d, ds, hd, hdpos⟩ := digits_head ha hwpos
  have hv := digits_valid ha w
  rw [hd] at hv
  have hvbase : Valid (a^ell) (d :: ds) := by
    intro e he
    exact Nat.lt_of_lt_of_le (hv e he) hpowell
  have hlen := digits_length_of_block ha hw
  rw [hd] at hlen
  simp at hlen
  have hdslen : ds.length = h := by omega
  have hbounds := cons_bounds (b := a^ell) (d := d) (ds := ds)
    hbase hdpos hvbase
  have hbounds' :
      (a^ell)^ds.length ≤ value (a^ell) (digitsBase a w) ∧
        value (a^ell) (digitsBase a w) < (a^ell)^(ds.length + 1) := by
    simpa [hd] using hbounds
  have hlow : a^(ell * h) ≤ value (a^ell) (digitsBase a w) := by
    calc
      a^(ell * h) = (a^ell)^h := by rw [Nat.pow_mul]
      _ = (a^ell)^ds.length := by rw [hdslen]
      _ ≤ value (a^ell) (digitsBase a w) := hbounds'.1
  have htailvalid : Valid (a^ell) ds := by
    intro e he
    exact hvbase e (List.mem_cons_of_mem _ he)
  have htail := value_lt (show 0 < a^ell by omega) htailvalid
  have htail' : value (a^ell) ds < (a^ell)^h := by
    simpa [hdslen] using htail
  have hdigit : d + 1 ≤ a := by
    have hdlt : d < a := hv d (List.mem_cons_self ..)
    omega
  have hstep : d * (a^ell)^h + value (a^ell) ds < (d + 1) * (a^ell)^h := by
    rw [Nat.add_mul]
    omega
  have hform :
      value (a^ell) (digitsBase a w) =
        d * (a^ell)^h + value (a^ell) ds := by
    rw [hd]
    simp [value, hdslen]
  have hupp : value (a^ell) (digitsBase a w) < a^(ell * h + 1) := by
    calc
      value (a^ell) (digitsBase a w) < (d + 1) * (a^ell)^h := by
        rw [hform]
        exact hstep
      _ ≤ a * (a^ell)^h := Nat.mul_le_mul_right _ hdigit
      _ = a^(ell * h + 1) := by
        rw [← Nat.pow_mul, Nat.pow_succ]
        ac_rfl
  exact ⟨hlow, hupp⟩

/-- Base-`a^ell` interpretation is bounded by the same digits shifted in base `a`.

The shift is the one forced by the leading digit position. -/
theorem value_pow_shift_le {a ell d : Nat} {ds : List Nat}
    (ha : 2 ≤ a) (hell : 2 ≤ ell) (hv : Valid a (d :: ds)) :
    value (a^ell) (d :: ds) ≤
      value a (d :: ds) * a^((ell - 1) * ds.length) := by
  induction ds generalizing d with
  | nil => simp [value]
  | cons e es ih =>
    have hv' : Valid a (e :: es) := by
      intro x hx
      exact hv x (List.mem_cons_of_mem _ hx)
    have htail := ih hv'
    have hpowone : 1 ≤ a^(ell - 1) := Nat.one_le_pow _ _ (by omega)
    have hscale : a^((ell - 1) * es.length) ≤
        a^((ell - 1) * es.length) * a^(ell - 1) := by
      exact Nat.le_mul_of_pos_right _ (by omega)
    have htail' : value (a^ell) (e :: es) ≤
        value a (e :: es) * a^((ell - 1) * (es.length + 1)) := by
      calc
        value (a^ell) (e :: es) ≤
            value a (e :: es) * a^((ell - 1) * es.length) := htail
        _ ≤ value a (e :: es) *
            (a^((ell - 1) * es.length) * a^(ell - 1)) :=
          Nat.mul_le_mul_left _ hscale
        _ = value a (e :: es) * a^((ell - 1) * (es.length + 1)) := by
          rw [← Nat.pow_add]
          congr 2
    have hhead : d * (a^ell)^(es.length + 1) =
        d * a^(es.length + 1) * a^((ell - 1) * (es.length + 1)) := by
      calc
        d * (a^ell)^(es.length + 1) =
            d * a^(ell * (es.length + 1)) := by rw [← Nat.pow_mul]
        _ = d * a^((es.length + 1) + (ell - 1) * (es.length + 1)) := by
          have hexp : ell * (es.length + 1) =
              (es.length + 1) + (ell - 1) * (es.length + 1) := by
            calc
              ell * (es.length + 1) = ((ell - 1) + 1) * (es.length + 1) := by
                rw [Nat.sub_add_cancel (by omega)]
              _ = (ell - 1) * (es.length + 1) + (es.length + 1) := by
                rw [Nat.add_mul, Nat.one_mul]
              _ = (es.length + 1) + (ell - 1) * (es.length + 1) := by ac_rfl
          rw [hexp]
        _ = d * (a^(es.length + 1) *
            a^((ell - 1) * (es.length + 1))) := by rw [Nat.pow_add]
        _ = d * a^(es.length + 1) *
            a^((ell - 1) * (es.length + 1)) := by ac_rfl
    calc
      value (a^ell) (d :: e :: es) =
          d * (a^ell)^(es.length + 1) + value (a^ell) (e :: es) := by
        simp [value]
      _ ≤ d * (a^ell)^(es.length + 1) +
          value a (e :: es) * a^((ell - 1) * (es.length + 1)) :=
        Nat.add_le_add_left htail' _
      _ = value a (d :: e :: es) *
          a^((ell - 1) * (e :: es).length) := by
        rw [hhead]
        simp only [List.length_cons]
        change d * a^(es.length + 1) * a^((ell - 1) * (es.length + 1)) +
            value a (e :: es) * a^((ell - 1) * (es.length + 1)) =
          (d * a^(es.length + 1) + value a (e :: es)) *
            a^((ell - 1) * (es.length + 1))
        rw [Nat.add_mul]

private theorem value_zero_transfer {a B : Nat} (ha : 0 < a) {ds : List Nat}
    (hzero : value a ds = 0) : value B ds = 0 := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    have hpow : 0 < a^ds.length := Nat.pow_pos ha
    have hsum : d * a^ds.length + value a ds = 0 := by
      simpa [value] using hzero
    have htail : value a ds = 0 := Nat.eq_zero_of_add_eq_zero_left hsum
    have hprod : d * a^ds.length = 0 := Nat.eq_zero_of_add_eq_zero_right hsum
    have hdigit : d = 0 :=
      (Nat.mul_eq_zero.mp hprod).resolve_right (Nat.ne_of_gt hpow)
    have htail' := ih htail
    simp [value, hdigit, htail']

/-- A nonzero suffix makes the base-`a^ell` value strictly smaller. -/
theorem value_pow_shift_lt {a ell d : Nat} {ds : List Nat}
    (ha : 2 ≤ a) (hell : 2 ≤ ell) (hv : Valid a (d :: ds))
    (hpos : 0 < value a ds) :
    value (a^ell) (d :: ds) <
      value a (d :: ds) * a^((ell - 1) * ds.length) := by
  cases ds with
  | nil => simp [value] at hpos
  | cons e es =>
    have hv' : Valid a (e :: es) := by
      intro x hx
      exact hv x (List.mem_cons_of_mem _ hx)
    have htail := value_pow_shift_le ha hell hv'
    have htailpos : 0 < value a (e :: es) := hpos
    have hpowpos : 0 < a^((ell - 1) * es.length) := Nat.pow_pos (by omega)
    have hpowgt : 1 < a^(ell - 1) := Nat.one_lt_pow (by omega) (by omega)
    have hqstrict : a^((ell - 1) * es.length) <
        a^((ell - 1) * es.length) * a^(ell - 1) := by
      calc
        a^((ell - 1) * es.length) =
            a^((ell - 1) * es.length) * 1 := by simp
        _ < a^((ell - 1) * es.length) * a^(ell - 1) :=
          Nat.mul_lt_mul_of_pos_left hpowgt hpowpos
    have htail' : value (a^ell) (e :: es) <
        value a (e :: es) * a^((ell - 1) * (es.length + 1)) := by
      calc
        value (a^ell) (e :: es) ≤
            value a (e :: es) * a^((ell - 1) * es.length) := htail
        _ < value a (e :: es) *
            (a^((ell - 1) * es.length) * a^(ell - 1)) :=
          Nat.mul_lt_mul_of_pos_left hqstrict htailpos
        _ = value a (e :: es) * a^((ell - 1) * (es.length + 1)) := by
          rw [← Nat.pow_add]
          congr 2
    have hhead : d * (a^ell)^(es.length + 1) =
        d * a^(es.length + 1) * a^((ell - 1) * (es.length + 1)) := by
      calc
        d * (a^ell)^(es.length + 1) =
            d * a^(ell * (es.length + 1)) := by rw [← Nat.pow_mul]
        _ = d * a^((es.length + 1) + (ell - 1) * (es.length + 1)) := by
          have hexp : ell * (es.length + 1) =
              (es.length + 1) + (ell - 1) * (es.length + 1) := by
            calc
              ell * (es.length + 1) = ((ell - 1) + 1) * (es.length + 1) := by
                rw [Nat.sub_add_cancel (by omega)]
              _ = (ell - 1) * (es.length + 1) + (es.length + 1) := by
                rw [Nat.add_mul, Nat.one_mul]
              _ = (es.length + 1) + (ell - 1) * (es.length + 1) := by ac_rfl
          rw [hexp]
        _ = d * (a^(es.length + 1) *
            a^((ell - 1) * (es.length + 1))) := by rw [Nat.pow_add]
        _ = d * a^(es.length + 1) *
            a^((ell - 1) * (es.length + 1)) := by ac_rfl
    calc
      value (a^ell) (d :: e :: es) =
          d * (a^ell)^(es.length + 1) + value (a^ell) (e :: es) := by
        simp [value]
      _ < d * (a^ell)^(es.length + 1) +
          value a (e :: es) * a^((ell - 1) * (es.length + 1)) :=
        Nat.add_lt_add_left htail' _
      _ = value a (d :: e :: es) *
          a^((ell - 1) * (e :: es).length) := by
        rw [hhead]
        simp only [List.length_cons]
        change d * a^(es.length + 1) * a^((ell - 1) * (es.length + 1)) +
            value a (e :: es) * a^((ell - 1) * (es.length + 1)) =
          (d * a^(es.length + 1) + value a (e :: es)) *
            a^((ell - 1) * (es.length + 1))
        rw [Nat.add_mul]

/-- Equality in the shifted comparison occurs exactly for a zero suffix. -/
theorem value_pow_shift_eq_iff {a ell d : Nat} {ds : List Nat}
    (ha : 2 ≤ a) (hell : 2 ≤ ell) (hv : Valid a (d :: ds)) :
    value (a^ell) (d :: ds) =
        value a (d :: ds) * a^((ell - 1) * ds.length) ↔
      value a ds = 0 := by
  constructor
  · intro heq
    by_cases hzero : value a ds = 0
    · exact hzero
    · have hlt := value_pow_shift_lt ha hell hv (Nat.pos_of_ne_zero hzero)
      rw [heq] at hlt
      exact False.elim (Nat.lt_irrefl _ hlt)
  · intro hzero
    have htail := value_zero_transfer (a := a) (B := a^ell) (by omega) hzero
    have hhead : d * (a^ell)^ds.length =
        d * a^ds.length * a^((ell - 1) * ds.length) := by
      calc
        d * (a^ell)^ds.length = d * a^(ell * ds.length) := by rw [← Nat.pow_mul]
        _ = d * a^(ds.length + (ell - 1) * ds.length) := by
          have hexp : ell * ds.length =
              ds.length + (ell - 1) * ds.length := by
            calc
              ell * ds.length = ((ell - 1) + 1) * ds.length := by
                rw [Nat.sub_add_cancel (by omega)]
              _ = (ell - 1) * ds.length + ds.length := by
                rw [Nat.add_mul, Nat.one_mul]
              _ = ds.length + (ell - 1) * ds.length := by ac_rfl
          rw [hexp]
        _ = d * (a^ds.length * a^((ell - 1) * ds.length)) := by
          rw [Nat.pow_add]
        _ = d * a^ds.length * a^((ell - 1) * ds.length) := by ac_rfl
    calc
      value (a^ell) (d :: ds) = d * (a^ell)^ds.length + value (a^ell) ds := by
        simp [value]
      _ = d * (a^ell)^ds.length := by rw [htail]; simp
      _ = d * a^ds.length * a^((ell - 1) * ds.length) := hhead
      _ = (d * a^ds.length + value a ds) *
          a^((ell - 1) * ds.length) := by rw [hzero]; simp
      _ = value a (d :: ds) * a^((ell - 1) * ds.length) := by simp [value]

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

/-- Every dependent-radix hit satisfies the exact exponent equation. -/
theorem dependent_hit_exponent {a ell s m h n : Nat}
    (ha : 2 ≤ a) (hell : 2 ≤ ell)
    (hhit : dependentHit a ell s m h n) :
    m + s = ell * h := by
  obtain ⟨hn, hm, hfloor⟩ := hhit
  have hdata := input_block_prefix_cell ha hm hn
  have hprefixval :
      prefixValue a (a^ell) (m - h) n =
        value (a^ell) (digitsBase a (n / a^(m - h))) :=
    prefix_value_eq_of_cell hdata.2
  have heq : a^s * n =
      value (a^ell) (digitsBase a (n / a^(m - h))) := by
    have hfloor' : a^s * n =
        prefixValue a (a^ell) (m - h) n := by
      simpa [rationalFloorHit] using hfloor
    rw [hprefixval] at hfloor'
    exact hfloor'
  have ht := dependent_target_bounds ha hell hdata.1
  have hlow : a^(m + s) ≤ a^s * n := by
    calc
      a^(m + s) = a^m * a^s := by rw [Nat.pow_add]
      _ ≤ n * a^s := Nat.mul_le_mul_right _ hn.1
      _ = a^s * n := by ac_rfl
  have hupp : a^s * n < a^(m + s + 1) := by
    calc
      a^s * n = n * a^s := by ac_rfl
      _ < a^(m + 1) * a^s :=
        Nat.mul_lt_mul_of_pos_right hn.2 (Nat.pow_pos (by omega))
      _ = a^((m + 1) + s) := by rw [← Nat.pow_add]
      _ = a^(m + s + 1) := by congr 1 <;> omega
  have htlow : a^(ell * h) ≤ a^s * n := by
    rw [heq]
    exact ht.1
  have htupp : a^s * n < a^(ell * h + 1) := by
    rw [heq]
    exact ht.2
  exact exponent_unique (b := a) (n := a^s * n)
    (j := m + s) (k := ell * h) (by omega)
    ⟨hlow, hupp⟩ ⟨htlow, htupp⟩

/-- The output prefix length of a dependent-radix hit is forced by the exponent. -/
theorem dependent_hit_prefix_length {a ell s m h n : Nat}
    (ha : 2 ≤ a) (hell : 2 ≤ ell)
    (hhit : dependentHit a ell s m h n) :
    h = (m + s) / ell := by
  have hexp : m + s = ell * h := dependent_hit_exponent ha hell hhit
  rw [hexp, Nat.mul_comm]
  exact (Nat.mul_div_cancel h (Nat.lt_of_lt_of_le (by decide) hell)).symm

/-- Every dependent-radix hit is a leading digit times a base power. -/
theorem dependent_hit_classification {a ell s m h n : Nat}
    (ha : 2 ≤ a) (hell : 2 ≤ ell)
    (hhit : dependentHit a ell s m h n) :
    ∃ d, 1 ≤ d ∧ d < a ∧ n = d * a^m := by
  have hexp : m + s = ell * h := dependent_hit_exponent ha hell hhit
  obtain ⟨hn, hm, hfloor⟩ := hhit
  have hdata := input_block_prefix_cell ha hm hn
  obtain ⟨d, ds, hd, hdpos⟩ :=
    digits_head ha (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hdata.1.1)
  have hv := digits_valid ha (n / a^(m - h))
  rw [hd] at hv
  have hdslen := digits_length_of_block ha hdata.1
  rw [hd] at hdslen
  simp at hdslen
  have hdslen' : ds.length = h := by omega
  have hwa : value a (d :: ds) = n / a^(m - h) := by
    simpa [hd] using (digits_value ha (n / a^(m - h)))
  have hfloor' : a^s * n =
      prefixValue a (a^ell) (m - h) n := by
    simpa [rationalFloorHit] using hfloor
  have hprefixval :
      prefixValue a (a^ell) (m - h) n = value (a^ell) (d :: ds) := by
    calc
      prefixValue a (a^ell) (m - h) n =
          value (a^ell) (digitsBase a (n / a^(m - h))) :=
        prefix_value_eq_of_cell hdata.2
      _ = value (a^ell) (d :: ds) := by rw [hd]
  have heq : a^s * n = value (a^ell) (d :: ds) := by
    rw [hprefixval] at hfloor'
    exact hfloor'
  have htotal : s + (m - h) + h = ell * h := by omega
  have hellpow : ell * h = (ell - 1) * h + h := by
    calc
      ell * h = ((ell - 1) + 1) * h := by
        rw [Nat.sub_add_cancel (by omega)]
      _ = (ell - 1) * h + h := by rw [Nat.add_mul, Nat.one_mul]
  have hshift : s + (m - h) = (ell - 1) * h := by omega
  have hdecomp : n = (n / a^(m - h)) * a^(m - h) + n % a^(m - h) := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod n (a^(m - h))).symm
  have hmain : a^s * ((n / a^(m - h)) * a^(m - h)) =
      (n / a^(m - h)) * a^((ell - 1) * h) := by
    calc
      a^s * ((n / a^(m - h)) * a^(m - h)) =
          (n / a^(m - h)) * (a^s * a^(m - h)) := by ac_rfl
      _ = (n / a^(m - h)) * a^(s + (m - h)) := by rw [← Nat.pow_add]
      _ = (n / a^(m - h)) * a^((ell - 1) * h) := by rw [hshift]
  have hbase_le :
      (n / a^(m - h)) * a^((ell - 1) * h) ≤ value (a^ell) (d :: ds) := by
    calc
      (n / a^(m - h)) * a^((ell - 1) * h) =
          a^s * ((n / a^(m - h)) * a^(m - h)) := hmain.symm
      _ ≤ a^s * ((n / a^(m - h)) * a^(m - h) + n % a^(m - h)) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ = a^s * n := by rw [← hdecomp]
      _ = value (a^ell) (d :: ds) := heq
  have hshift_le := value_pow_shift_le ha hell hv
  have hshift_le' : value (a^ell) (d :: ds) ≤
      (n / a^(m - h)) * a^((ell - 1) * h) := by
    calc
      value (a^ell) (d :: ds) ≤
          value a (d :: ds) * a^((ell - 1) * ds.length) := hshift_le
      _ = (n / a^(m - h)) * a^((ell - 1) * h) := by
        rw [hwa, hdslen']
  have hteq : value (a^ell) (d :: ds) =
      value a (d :: ds) * a^((ell - 1) * ds.length) := by
    calc
      value (a^ell) (d :: ds) =
          (n / a^(m - h)) * a^((ell - 1) * h) :=
        Nat.le_antisymm hshift_le' hbase_le
      _ = value a (d :: ds) * a^((ell - 1) * ds.length) := by
        rw [hwa, hdslen']
  have htailzero : value a ds = 0 :=
    (value_pow_shift_eq_iff ha hell hv).mp hteq
  have hcancel :
      (n / a^(m - h)) * a^(m - h) + n % a^(m - h) =
        (n / a^(m - h)) * a^(m - h) := by
    have hmul : a^s *
          ((n / a^(m - h)) * a^(m - h) + n % a^(m - h)) =
        a^s * ((n / a^(m - h)) * a^(m - h)) := by
      calc
        a^s * ((n / a^(m - h)) * a^(m - h) + n % a^(m - h)) =
            a^s * n := by rw [← hdecomp]
        _ = value (a^ell) (d :: ds) := heq
        _ = (n / a^(m - h)) * a^((ell - 1) * h) :=
          Nat.le_antisymm hshift_le' hbase_le
        _ = a^s * ((n / a^(m - h)) * a^(m - h)) := hmain.symm
    exact Nat.eq_of_mul_eq_mul_left (n := a^s) (Nat.pow_pos (by omega)) hmul
  have hrem : n % a^(m - h) = 0 := by omega
  have hnlow : n = (n / a^(m - h)) * a^(m - h) := by
    simpa [hrem] using hdecomp
  have hweq : n / a^(m - h) = d * a^h := by
    calc
      n / a^(m - h) = value a (d :: ds) := hwa.symm
      _ = d * a^ds.length + value a ds := by simp [value]
      _ = d * a^h := by rw [hdslen', htailzero]; simp
  refine ⟨d, by omega, hv d (List.mem_cons_self ..), ?_⟩
  calc
    n = (n / a^(m - h)) * a^(m - h) := hnlow
    _ = (d * a^h) * a^(m - h) := by rw [hweq]
    _ = d * (a^h * a^(m - h)) := by rw [Nat.mul_assoc]
    _ = d * a^m := by rw [← Nat.pow_add]; congr 2; omega

/-- A permitted monomial gives a dependent-radix hit at the forced prefix. -/
theorem dependent_monomial_hit {a ell s m h d : Nat}
    (ha : 2 ≤ a) (hdpos : 1 ≤ d) (hdlt : d < a)
    (hm : h ≤ m) (hexp : m + s = ell * h) :
    dependentHit a ell s m h (d * a^m) := by
  have hpow : 0 < a^(m - h) := Nat.pow_pos (by omega)
  have hsum : h + (m - h) = m := by omega
  have hnblock : inputBlock a m (d * a^m) := by
    refine ⟨?_, ?_⟩
    · simpa using Nat.mul_le_mul_right (a^m) hdpos
    · calc
        d * a^m < a * a^m := Nat.mul_lt_mul_of_pos_right hdlt (Nat.pow_pos (by omega))
        _ = a^(m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlow : (d * a^h) * a^(m - h) ≤ d * a^m := by
    calc
      (d * a^h) * a^(m - h) = d * (a^h * a^(m - h)) := by rw [Nat.mul_assoc]
      _ ≤ d * a^m := by rw [← Nat.pow_add, hsum]; exact Nat.le_refl _
  have hupp : d * a^m < (d * a^h + 1) * a^(m - h) := by
    calc
      d * a^m = (d * a^h) * a^(m - h) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, hsum]
      _ < (d * a^h) * a^(m - h) + a^(m - h) :=
        Nat.lt_add_of_pos_right hpow
      _ = (d * a^h + 1) * a^(m - h) := by rw [Nat.add_mul, Nat.one_mul]
  have hdiv : (d * a^m) / a^(m - h) = d * a^h :=
    Nat.div_eq_of_lt_le hlow hupp
  have hvalid : Valid a (d :: List.replicate h 0) := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hdlt
    · have hezero := (List.mem_replicate.mp he).2
      omega
  have hdigit : digitsBase a (d * a^h) = d :: List.replicate h 0 := by
    have hvalue : value a (d :: List.replicate h 0) = d * a^h := by
      simp [value, value_replicate_zero]
    have hdigits := digits_of_word ha hdpos hvalid
    rw [hvalue] at hdigits
    exact hdigits
  have hpv : prefixValue a (a^ell) (m - h) (d * a^m) =
      value (a^ell) (d :: List.replicate h 0) := by
    unfold prefixValue
    rw [hdiv, hdigit]
  have htarget : value (a^ell) (d :: List.replicate h 0) =
      d * (a^ell)^h := by
    simp [value, value_replicate_zero]
  have hhit : rationalFloorHit (a^s) 1
      (prefixValue a (a^ell) (m - h) (d * a^m)) (d * a^m) := by
    simp only [rationalFloorHit, Nat.div_one]
    rw [hpv, htarget]
    calc
      a^s * (d * a^m) = d * (a^s * a^m) := by ac_rfl
      _ = d * a^(s + m) := by rw [← Nat.pow_add]
      _ = d * a^(ell * h) := by rw [Nat.add_comm s m, hexp]
      _ = d * (a^ell)^h := by rw [Nat.pow_mul]
  exact ⟨hnblock, hm, hhit⟩

/-- A finite input block has a dependent-radix hit exactly at the stated congruence. -/
theorem dependent_radix_block_hit_iff {a ell s m : Nat}
    (ha : 2 ≤ a) (hell : 2 ≤ ell) :
    (∃ h n, dependentHit a ell s m h n) ↔
      (m + s) % ell = 0 ∧ m + s ≤ ell * m := by
  constructor
  · rintro ⟨h, n, hhit⟩
    have hexp : m + s = ell * h := dependent_hit_exponent ha hell hhit
    refine ⟨?_, ?_⟩
    · exact Nat.mod_eq_zero_of_dvd ⟨h, hexp⟩
    · exact hexp ▸ Nat.mul_le_mul_left ell hhit.2.1
  · rintro ⟨hmod, hbound⟩
    let h := (m + s) / ell
    have hmul : m + s = ell * h := by
      have hdiv := Nat.div_add_mod (m + s) ell
      rw [hmod] at hdiv
      dsimp [h]
      omega
    have hmul' : h * ell = m + s := by
      rw [hmul, Nat.mul_comm]
    have hmul_bound : h * ell ≤ m * ell := by
      calc
        h * ell = m + s := hmul'
        _ ≤ ell * m := hbound
        _ = m * ell := by rw [Nat.mul_comm]
    have hle : h ≤ m := Nat.le_of_mul_le_mul_right hmul_bound (by omega)
    refine ⟨h, 1 * a^m, ?_⟩
    simpa using dependent_monomial_hit (ell := ell) (s := s) (m := m)
      (h := h) (d := 1) ha (by decide) (by omega) hle hmul

end CrossBase
