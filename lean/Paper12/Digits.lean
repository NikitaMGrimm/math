import Paper12.Spec

namespace Paper12

def value (b : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * b^ds.length + value b ds

theorem value_append (b : Nat) (xs ys : List Nat) :
    value b (xs ++ ys) = value b xs * b^ys.length + value b ys := by
  induction xs with
  | nil => simp [value]
  | cons d xs ih =>
    simp only [List.cons_append, value, ih, List.length_append, Nat.pow_add, Nat.add_mul]
    simp [Nat.mul_assoc, Nat.add_assoc]

def Valid (b : Nat) (ds : List Nat) : Prop := ∀ d ∈ ds, d < b

theorem value_lt {b : Nat} (_hb : 0 < b) {ds : List Nat} (hv : Valid b ds) :
    value b ds < b^ds.length := by
  induction ds with
  | nil => simp [value]
  | cons a ds ih =>
    have h := ih (fun d hd => hv d (List.mem_cons_of_mem _ hd))
    have ha := hv a (List.mem_cons_self ..)
    have hw := Nat.mul_le_mul_right (b^ds.length) (show a+1 ≤ b by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hw
    simpa only [value, List.length_cons, Nat.pow_succ', Nat.mul_comm b] using
      (show a * b^ds.length + value b ds < b^ds.length * b by
        rw [Nat.mul_comm (b^ds.length) b]; omega)

theorem digits_spec {b : Nat} (hb : 2 ≤ b) (n : Nat) :
    Valid b (digitsBase b n) ∧ value b (digitsBase b n) = n ∧
      (0 < n → ∃ d ds, digitsBase b n = d :: ds ∧ 0 < d) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digitsBase, dif_pos hb]
    split
    next h =>
      exact ⟨fun d hd => by simpa using (List.mem_singleton.mp hd ▸ h : d < b),
        by simp [value], fun hn => ⟨n, [], rfl, hn⟩⟩
    next h =>
      have hn : 0 < n := by omega
      obtain ⟨hv, he, hh⟩ := ih (n/b) (Nat.div_lt_self hn (by omega))
      have hq : 0 < n/b := Nat.div_pos (by omega) (by omega)
      obtain ⟨d, ds, hd, hp⟩ := hh hq
      refine ⟨?_, ?_, fun _ => ⟨d, ds ++ [n%b], by rw [hd]; rfl, hp⟩⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hv a ha
        · simpa [List.mem_singleton.mp ha] using Nat.mod_lt n (show 0 < b by omega)
      · rw [value_append, he]
        simpa [value, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n b

theorem digits_valid {b : Nat} (hb : 2 ≤ b) (n : Nat) : Valid b (digitsBase b n) := (digits_spec hb n).1
theorem digits_value {b : Nat} (hb : 2 ≤ b) (n : Nat) : value b (digitsBase b n) = n := (digits_spec hb n).2.1
theorem digits_head {b n : Nat} (hb : 2 ≤ b) (hn : 0 < n) : ∃ d ds, digitsBase b n = d :: ds ∧ 0 < d := (digits_spec hb n).2.2 hn

theorem cons_bounds {b d : Nat} {ds : List Nat} (hb : 2 ≤ b) (hd : 0 < d)
    (hv : Valid b (d :: ds)) :
    b^ds.length ≤ value b (d :: ds) ∧ value b (d :: ds) < b^(ds.length+1) := by
  have h := Nat.mul_le_mul_right (b^ds.length) hd
  simp only [Nat.one_mul] at h
  exact ⟨by simp only [value]; omega, value_lt (by omega) hv⟩

theorem exponent_unique {b n j k : Nat} (hb : 1 < b)
    (hj : b^j ≤ n ∧ n < b^(j+1)) (hk : b^k ≤ n ∧ n < b^(k+1)) : j = k := by
  have h₁ := (Nat.pow_lt_pow_iff_right hb).mp (Nat.lt_of_le_of_lt hj.1 hk.2)
  have h₂ := (Nat.pow_lt_pow_iff_right hb).mp (Nat.lt_of_le_of_lt hk.1 hj.2)
  omega

theorem value_injective {b : Nat} (hb : 2 ≤ b) {xs ys : List Nat}
    (hx : Valid b xs) (hy : Valid b ys) (hl : xs.length = ys.length)
    (he : value b xs = value b ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons c ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have hx' : Valid b xs := fun d hd => hx d (List.mem_cons_of_mem _ hd)
      have hy' : Valid b ys := fun d hd => hy d (List.mem_cons_of_mem _ hd)
      have h₁ := value_lt (by omega) hx'
      have h₂ := value_lt (by omega) hy'
      rw [← hl] at h₂
      simp only [value, ← hl] at he
      have quo (d w : Nat) (hw : w < b^xs.length) :
          (d*b^xs.length + w)/b^xs.length = d :=
        Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
      have hac : a = c := by
        rw [← quo a _ h₁, he, quo c _ h₂]
      subst c
      have ht : value b xs = value b ys := by omega
      rw [ih hx' hy' hl ht]

theorem digits_of_word {b d : Nat} {ds : List Nat} (hb : 2 ≤ b) (hd : 0 < d)
    (hv : Valid b (d :: ds)) : digitsBase b (value b (d::ds)) = d::ds := by
  have bounds := cons_bounds hb hd hv
  have hn : 0 < value b (d::ds) := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) bounds.1
  obtain ⟨c, cs, hc, hp⟩ := digits_head hb hn
  have hv' := digits_valid hb (value b (d::ds))
  have he := digits_value hb (value b (d::ds))
  rw [hc] at hv' he ⊢
  have bounds' := cons_bounds hb hp hv'
  rw [he] at bounds'
  apply value_injective hb hv' hv _ he
  simp [exponent_unique hb bounds' bounds]

theorem digits_prefix_div {b : Nat} (hb : 2 ≤ b) (t n : Nat) (hn : 0 < n/b^t) :
    digitsBase b (n/b^t) <+: digitsBase b n := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hn ⊢
    have hq : 0 < n / b := by
      have := Nat.div_le_self (n/b) (b^t); omega
    have hnb : ¬ n < b := fun h => by simp [Nat.div_eq_of_lt h] at hq
    have h := ih (n/b) hn
    conv => rhs; rw [digitsBase, dif_pos hb, dif_neg hnb]
    exact h.trans ⟨[n%b], rfl⟩

/-- A positive base-\(b\) word is a prefix exactly when its value is the
    quotient after deleting a suffix of some base-\(b\) word. -/
theorem digits_prefix_iff {b a n : Nat} (hb : 2 ≤ b) (ha : 0 < a) :
    digitsBase b a <+: digitsBase b n ↔
      ∃ k, a * b^k ≤ n ∧ n < (a + 1) * b^k := by
  constructor
  · intro hprefix
    obtain ⟨ds, hds⟩ := hprefix
    have hvn := digits_valid hb n
    rw [← hds] at hvn
    have hvds : Valid b ds := fun d hd => hvn d (List.mem_append_right _ hd)
    have hlt := value_lt (show 0 < b by omega) hvds
    have he : a * b^ds.length + value b ds = n := by
      calc
        a * b^ds.length + value b ds = value b (digitsBase b a ++ ds) := by
          rw [value_append, digits_value hb a]
        _ = value b (digitsBase b n) := by rw [hds]
        _ = n := digits_value hb n
    refine ⟨ds.length, ?_, ?_⟩
    · omega
    · rw [Nat.add_mul]
      omega
  · rintro ⟨k, hlo, hhi⟩
    have hq : n / b^k = a := Nat.div_eq_of_lt_le hlo hhi
    have hqpos : 0 < n / b^k := by simpa [hq] using ha
    simpa [hq] using (digits_prefix_div hb k n hqpos)

/-- The interval cells for a fixed positive prefix are pairwise disjoint. -/
theorem prefix_cell_unique {b a n k l : Nat} (hb : 2 ≤ b) (ha : 0 < a)
    (hk : a * b^k ≤ n ∧ n < (a + 1) * b^k)
    (hl : a * b^l ≤ n ∧ n < (a + 1) * b^l) :
    k = l := by
  have sep : ∀ {i j : Nat}, i < j → (a + 1) * b^i ≤ a * b^j := by
    intro i j hij
    have hpow : b^i * 2 ≤ b^j := by
      calc
        b^i * 2 ≤ b^i * b := Nat.mul_le_mul_left _ hb
        _ = b^(i + 1) := by rw [Nat.pow_succ]
        _ ≤ b^j := Nat.pow_le_pow_right (by omega) (by omega)
    have ha' : a + 1 ≤ 2 * a := by omega
    calc
      (a + 1) * b^i ≤ (2 * a) * b^i := Nat.mul_le_mul_right _ ha'
      _ = a * (b^i * 2) := by ac_rfl
      _ ≤ a * b^j := Nat.mul_le_mul_left _ hpow
  by_cases h : k = l
  · exact h
  · rcases Nat.lt_or_gt_of_ne h with hkl | hlk
    · have hsep := sep hkl
      omega
    · have hsep := sep hlk
      omega

/-- A positive prefix has exactly one suffix length in the cell characterization. -/
theorem digits_prefix_cell_exists_unique {b a n : Nat} (hb : 2 ≤ b) (ha : 0 < a)
    (hprefix : digitsBase b a <+: digitsBase b n) :
    ∃ k, (a * b^k ≤ n ∧ n < (a + 1) * b^k) ∧
      ∀ l, (a * b^l ≤ n ∧ n < (a + 1) * b^l) → l = k := by
  obtain ⟨k, hk⟩ := (digits_prefix_iff hb ha).mp hprefix
  refine ⟨k, hk, ?_⟩
  intro l hl
  exact (prefix_cell_unique (k := k) (l := l) hb ha hk hl).symm

theorem digits_ten_decimal : digitsBase 10 10 = [1, 0] := by simp [digitsBase]
theorem digits_ten_binary : digitsBase 2 10 = [1, 0, 1, 0] := by simp [digitsBase]

end Paper12
