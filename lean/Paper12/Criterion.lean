import Paper12.Digits

namespace Paper12

private def ones : Nat → Nat
  | 0 => 0
  | h+1 => 10^h + ones h

private theorem ones_eq (h : Nat) : 9 * ones h + 1 = 10^h := by
  induction h with
  | zero => decide
  | succ h ih => simp only [ones, Nat.pow_succ, Nat.mul_add]; omega

private theorem weights (h : Nat) : 10^h = 5^h * 2^h := Nat.mul_pow 5 2 h

/-- Upper bounds for the copied tail and its digitwise complement. -/
private theorem bit_bounds (ds : List Nat) (s : Nat) (bits : Valid 2 ds)
    (scale : ∀ j, j < ds.length → 5^j ≤ s) :
    value 10 ds ≤ s * value 2 ds ∧
    ones ds.length + s * value 2 ds + s ≤ value 10 ds + s * 2^ds.length := by
  induction ds with
  | nil => simp [ones, value]
  | cons d ds ih =>
    have hd := bits d (List.mem_cons_self ..)
    have h := ih (fun a ha => bits a (List.mem_cons_of_mem _ ha))
      (fun j hj => scale j (by simp; omega))
    have ht := Nat.mul_le_mul_right (2^ds.length) (scale ds.length (by simp))
    rw [← weights] at ht
    have hstep : s * 2^(ds.length+1) = s*2^ds.length + s*2^ds.length := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
    have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl <;>
      simp only [List.length_cons, ones, value, Nat.zero_mul, Nat.one_mul, Nat.zero_add,
        Nat.mul_add, hstep] <;> omega

/-- A copied binary/decimal tail can be chosen by bisecting its binary cell. -/
private theorem choose_bits (h x y s : Nat) (lo : y ≤ x)
    (hi : x + ones h < y+s*2^h) :
    ∃ ds : List Nat, ds.length = h ∧ Valid 2 ds ∧
      y+s*value 2 ds ≤ x+value 10 ds ∧ x+value 10 ds < y+s*(value 2 ds+1) := by
  induction h generalizing x y with
  | zero =>
    exact ⟨[], rfl, by simp [Valid], by simpa [value] using lo, by simpa [value, ones] using hi⟩
  | succ h ih =>
    have step : s*2^(h+1) = s*2^h + s*2^h := by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
    simp only [ones, step] at hi
    by_cases left : x+ones h < y+s*2^h
    · obtain ⟨ds, hl, hv, h₁, h₂⟩ := ih x y lo left
      exact ⟨0::ds, by simp [hl], by simpa [Valid] using hv, by simpa [value] using h₁,
        by simpa [value] using h₂⟩
    · have ho := ones_eq h
      obtain ⟨ds, hl, hv, h₁, h₂⟩ := ih (x+10^h) (y+s*2^h) (by omega) (by omega)
      refine ⟨1::ds, by simp [hl], by simpa [Valid] using hv, ?_, ?_⟩
      · simp only [value, Nat.one_mul, hl, Nat.mul_add]; omega
      · simp only [value, Nat.one_mul, hl, Nat.mul_add, Nat.mul_one] at h₂ ⊢; omega

private theorem log_bounds (P : Nat) (hp : P ≠ 0) :
    2^P.log2 ≤ P ∧ P < 2^(P.log2+1) :=
  ⟨(Nat.le_log2 hp).mp (by omega), (Nat.log2_lt hp).mp (by omega)⟩

private theorem match_bound {h n : Nat} (hn : 10^h ≤ n ∧ n < 10^(h+1))
    (hit : IsA181929 n) : 5*10^h < 9*2^(10^h).log2 := by
  obtain ⟨positive, tail, ht⟩ := hit
  obtain ⟨d, ds, hd, hp⟩ := digits_head (by decide : 2 ≤ 10) positive
  rw [hd] at ht
  have decimal := digits_valid (by decide : 2 ≤ 10) n
  have he := digits_value (by decide : 2 ≤ 10) n
  rw [hd] at decimal he
  have binary := digits_valid (by decide : 2 ≤ 2) n
  have hb := digits_value (by decide : 2 ≤ 2) n
  rw [← ht] at binary hb
  have one := binary d (by simp)
  have : d = 1 := by omega
  subst d
  have hh := cons_bounds (by decide : 2 ≤ 10) hp decimal
  rw [he] at hh
  have hl := exponent_unique (by decide : 1 < 10) hh hn
  simp only [value, Nat.one_mul, hl] at he
  let s := 2^tail.length
  have bits : Valid 2 ds := fun a ha => binary a (by simp [ha])
  have tailValid : Valid 2 tail := fun a ha => binary a (List.mem_append_right _ ha)
  have htlt := value_lt (by decide : 0 < 2) tailValid
  rw [value_append] at hb
  simp only [value, Nat.one_mul, hl, Nat.add_mul] at hb
  change 2^h*s + value 2 ds*s + value 2 tail = n at hb
  change value 2 tail < s at htlt
  rw [Nat.mul_comm (2^h), Nat.mul_comm (value 2 ds)] at hb
  have hlow : s * 2^h ≤ 10^h := by
    apply Nat.le_of_not_gt
    intro bad
    have smaller : 5^h < s := by
      rw [weights] at bad
      exact Nat.lt_of_mul_lt_mul_right bad
    have cmp := (bit_bounds ds s bits (fun j hj =>
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : j ≤ h)) (by omega))).1
    omega
  have dsBound := value_lt (by decide : 0 < 2) bits
  rw [hl] at dsBound
  have cut := Nat.mul_le_mul_left s (show value 2 ds + 1 ≤ 2^h by omega)
  rw [Nat.mul_add, Nat.mul_one] at cut
  have hhigh : 10^h < s*2^h + s*2^h := by omega
  have scale : ∀ j, j < ds.length → 5^j ≤ s := by
    intro j hj
    have upper : 5^h < s+s := by
      rw [weights, ← Nat.add_mul] at hhigh
      exact Nat.lt_of_mul_lt_mul_right hhigh
    have step := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : j+1 ≤ h)
    rw [Nat.pow_succ] at step
    omega
  have cmp := (bit_bounds ds s bits scale).2
  rw [hl] at cmp
  have hq : s*2^h = 2^(10^h).log2 := by
    change 2^tail.length*2^h = _
    rw [← Nat.pow_add]
    congr 1
    apply exponent_unique (by decide : 1 < 2) _ (log_bounds _ (Nat.ne_of_gt (Nat.pow_pos (by decide))))
    change 2^(tail.length+h) ≤ 10^h ∧ 10^h < 2^(tail.length+h+1)
    simpa [Nat.pow_succ, Nat.pow_add, s, Nat.mul_two] using And.intro hlow hhigh
  have ho := ones_eq h
  omega

private theorem make_match (h : Nat) (good : 5*10^h < 9*2^(10^h).log2) :
    ∃ n, 10^h ≤ n ∧ n < 10^(h+1) ∧ IsA181929 n := by
  let m := (10^h).log2
  have pos : 0 < 10^h := Nat.pow_pos (by decide)
  have hle : h ≤ m := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr (Nat.pow_le_pow_left (by decide) _)
  let s := 2^(m-h)
  have hs : s*2^h = 2^m := by
    change 2^(m-h)*2^h = _
    rw [← Nat.pow_add, Nat.sub_add_cancel hle]
  have lo := (log_bounds _ (Nat.ne_of_gt pos)).1
  have ho := ones_eq h
  obtain ⟨ds, hl, hv, hlo, hhi⟩ := choose_bits h (10^h) (2^m) s lo (by
    change 5*10^h < 9*2^m at good; omega)
  let w := 1::ds
  have bin : Valid 2 w := by simpa [w, Valid] using hv
  have dec : Valid 10 w := fun a ha => Nat.lt_trans (bin a ha) (by decide)
  have hdec := digits_of_word (by decide : 2 ≤ 10) (by decide : 0 < 1) dec
  have hbin := digits_of_word (by decide : 2 ≤ 2) (by decide : 0 < 1) bin
  have bounds := cons_bounds (by decide : 2 ≤ 10) (by decide : 0 < 1) dec
  rw [hl] at bounds
  refine ⟨value 10 w, bounds.1, bounds.2, Nat.le_trans pos bounds.1, ?_⟩
  have quotient : value 10 w / s = value 2 w := by
    apply Nat.div_eq_of_lt_le
    · simpa only [w, value, Nat.one_mul, hl, Nat.mul_comm _ s, Nat.mul_add, hs] using hlo
    · simpa only [w, value, Nat.one_mul, hl, Nat.mul_comm _ s, Nat.add_assoc, Nat.mul_add, hs] using hhi
  have qpos : 0 < value 10 w / s := by
    rw [quotient]; simp [w, value, Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2))
      (Nat.le_add_right (2^ds.length) (value 2 ds))]
  have pref := digits_prefix_div (by decide : 2 ≤ 2) (m-h) (value 10 w) qpos
  change digitsBase 2 (value 10 w / s) <+: _ at pref
  rw [quotient, hbin] at pref
  rw [hdec]; exact pref

theorem missing_succ_iff (h : Nat) :
    IsA341282 (h+1) ↔ 9*2^(10^h).log2 ≤ 5*10^h := by
  simp only [IsA341282, Nat.add_sub_cancel]
  constructor
  · intro hmiss
    apply Nat.le_of_not_gt
    intro good
    obtain ⟨n, lo, hi, hit⟩ := make_match h good
    exact hmiss.2 n lo hi hit
  · intro bad
    exact ⟨by omega, fun n lo hi hit => by have := match_bound ⟨lo, hi⟩ hit; omega⟩

theorem missing_criterion {k : Nat} (hk : 2 ≤ k) :
    IsA341282 k ↔ 5*10^(k-1) ≥ 9*2^(10^(k-1)).log2 := by
  have h := missing_succ_iff (k-1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h

theorem one_matches : IsA181929 1 := by simp [IsA181929, digitsBase]
theorem one_not_missing : ¬ IsA341282 1 := fun h => h.2 1 (by decide) (by decide) one_matches

end Paper12
