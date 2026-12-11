import Paper12.Digits

namespace PrimePrefix

/-!
This module formalizes the exact, elementary part of the prime-prefix cluster.

The selected source cluster is the prime-prefix chain definitions and comparable-
pair identities from the prime-prefix notes and the prime/perfect-power prefix
preprint.  The analytic estimates for prime pairs, widths, and chain heights
remain outside this module.

The workspace has no imported number-theory library.  `primeTest` is therefore
the finite trial-division predicate used by the executable checks below.  The
word relation itself is inherited from `Paper12.digitsBase` and is reduced to
the exact integer cell inequalities.
-/

open Paper12

/-- A finite trial-division test for primality. -/
def primeTest (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => d < 2 || n % d ≠ 0)

/-- The prime predicate used by the finite prime-prefix definitions. -/
def Prime (n : Nat) : Prop := primeTest n = true

instance primeDecidable (n : Nat) : Decidable (Prime n) := by
  unfold Prime
  infer_instance

theorem prime_iff_trial_division {n : Nat} :
    Prime n ↔ 2 ≤ n ∧ ∀ d, d < n → (d < 2 ∨ n % d ≠ 0) := by
  unfold Prime primeTest
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hn, hd⟩
    refine ⟨hn, ?_⟩
    intro d hdn
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right
      have hbool := hd d ((List.mem_range).mpr hdn)
      rw [Bool.or_eq_true] at hbool
      exact of_decide_eq_true (hbool.resolve_left (by simpa using hd2))
  · rintro ⟨hn, hd⟩
    refine ⟨hn, ?_⟩
    intro d hdmem
    have hdn : d < n := (List.mem_range.mp hdmem)
    have hor := hd d hdn
    rw [Bool.or_eq_true]
    exact hor.elim (fun h => by simp [h]) (fun h => by simp [h])

theorem prime_ge_two {n : Nat} (h : Prime n) : 2 ≤ n :=
  (prime_iff_trial_division.mp h).1

theorem prime_two : Prime 2 := by
  change primeTest 2 = true
  decide

theorem prime_three : Prime 3 := by
  change primeTest 3 = true
  decide

theorem not_prime_four : ¬ Prime 4 := by
  change ¬primeTest 4 = true
  decide

/-- The integer cell consisting of a fixed prefix `u` and suffix length `k`. -/
def Cell (b u v k : Nat) : Prop :=
  u * b^k ≤ v ∧ v < (u + 1) * b^k

/-- The ordinary proper prefix relation on positive base-`b` words. -/
def ProperPrefix (b u v : Nat) : Prop :=
  0 < u ∧ digitsBase b u <+: digitsBase b v ∧
    digitsBase b u ≠ digitsBase b v

instance properPrefixDecidable (b u v : Nat) : Decidable (ProperPrefix b u v) := by
  unfold ProperPrefix
  infer_instance

/-- A prime comparable pair in the prefix poset. -/
def PrimePrefix (b u v : Nat) : Prop :=
  Prime u ∧ Prime v ∧ ProperPrefix b u v

instance primePrefixDecidable (b u v : Nat) : Decidable (PrimePrefix b u v) := by
  unfold PrimePrefix
  infer_instance

/-- Prefix equality at equal lengths collapses the suffix. -/
theorem prefix_eq_of_length_eq {α : Type} {xs ys : List α}
    (h : xs <+: ys) (hl : xs.length = ys.length) : xs = ys := by
  obtain ⟨zs, rfl⟩ := h
  cases zs with
  | nil => simp at hl ⊢
  | cons z zs => simp at hl

theorem proper_digit_prefix_length_lt {α : Type} {xs ys : List α}
    (h : xs <+: ys) (hne : xs ≠ ys) : xs.length < ys.length := by
  apply Nat.lt_of_le_of_ne (List.IsPrefix.length_le h)
  intro hl
  exact hne (prefix_eq_of_length_eq h hl)

/-- The cell inequalities are exactly the proper digit-prefix condition. -/
theorem properPrefix_iff_cell {b u v : Nat} (hb : 2 ≤ b) (hu : 0 < u) :
    ProperPrefix b u v ↔ ∃ k, 0 < k ∧ Cell b u v k := by
  constructor
  · rintro ⟨_, hpref, hne⟩
    obtain ⟨k, hk⟩ := (digits_prefix_iff hb hu).mp hpref
    refine ⟨k, ?_, hk⟩
    have hk0 : k ≠ 0 := by
      intro hk0
      subst k
      simp only [Nat.pow_zero, Nat.mul_one, Nat.add_one_mul] at hk
      have huv : u = v := by omega
      exact hne (congrArg (digitsBase b) huv)
    exact Nat.pos_of_ne_zero hk0
  · rintro ⟨k, hk, hcell⟩
    refine ⟨hu, (digits_prefix_iff hb hu).mpr ⟨k, hcell⟩, ?_⟩
    intro heq
    have huv : u = v := by
      have hv := congrArg (value b) heq
      rw [digits_value hb u, digits_value hb v] at hv
      exact hv
    subst v
    have hpow : 1 < b^k := Nat.one_lt_pow (Nat.ne_of_gt hk) (by omega)
    have hmul : u < u * b^k := by
      have := Nat.mul_lt_mul_of_pos_left hpow hu
      simpa using this
    exact (Nat.not_lt_of_ge hcell.1) hmul

/-- A cell is an append by a unique bounded suffix value. -/
theorem cell_iff_append {b u v k : Nat} :
    Cell b u v k ↔ ∃ r, r < b^k ∧ v = b^k * u + r := by
  constructor
  · intro h
    let r := v - u * b^k
    refine ⟨r, ?_, ?_⟩
    · dsimp [r]
      have hupper : v < u * b^k + b^k := by
        simpa [Nat.add_mul] using h.2
      rw [Nat.sub_lt_iff_lt_add h.1]
      simpa [Nat.add_comm] using hupper
    · dsimp [r]
      have hadd := Nat.sub_add_cancel h.1
      simpa [Nat.mul_comm, Nat.add_comm] using hadd.symm
  · rintro ⟨r, hr, rfl⟩
    constructor
    · calc
        u * b^k = b^k * u := Nat.mul_comm _ _
        _ ≤ b^k * u + r := Nat.le_add_right _ _
    · have hlt := Nat.add_lt_add_left hr (b^k * u)
      calc
        b^k * u + r < b^k * u + b^k := hlt
        _ = (u + 1) * b^k := by rw [Nat.add_mul]; simp [Nat.mul_comm]

/-- Proper prefixes have the exact appended-block description. -/
theorem properPrefix_iff_append {b u v : Nat} (hb : 2 ≤ b) (hu : 0 < u) :
    ProperPrefix b u v ↔
      ∃ k r, 0 < k ∧ r < b^k ∧ v = b^k * u + r := by
  rw [properPrefix_iff_cell hb hu]
  constructor
  · rintro ⟨k, hk, hcell⟩
    obtain ⟨r, hr, hv⟩ := cell_iff_append.mp hcell
    exact ⟨k, r, hk, hr, hv⟩
  · rintro ⟨k, r, hk, hr, hv⟩
    exact ⟨k, hk, cell_iff_append.mpr ⟨r, hr, hv⟩⟩

/-- A prime comparable pair is a prime append with a positive suffix length. -/
theorem primePrefix_iff_append {b u v : Nat} (hb : 2 ≤ b) :
    PrimePrefix b u v ↔
      Prime u ∧ Prime v ∧
        ∃ k r, 0 < k ∧ r < b^k ∧ v = b^k * u + r := by
  constructor
  · rintro ⟨hu, hv, hpref⟩
    have hupos : 0 < u := Nat.lt_of_lt_of_le (by omega) (prime_ge_two hu)
    exact ⟨hu, hv, (properPrefix_iff_append hb hupos).mp hpref⟩
  · rintro ⟨hu, hv, happ⟩
    have hupos : 0 < u := Nat.lt_of_lt_of_le (by omega) (prime_ge_two hu)
    exact ⟨hu, hv, (properPrefix_iff_append hb hupos).mpr happ⟩

/-- The appended remainder is unique once the prefix and length are fixed. -/
theorem append_remainder_unique {b u v k r s : Nat}
    (hvr : v = b^k * u + r) (hvs : v = b^k * u + s) : r = s := by
  omega

/-- The suffix length of a positive proper prefix is unique. -/
theorem suffix_length_unique {b u v k l r s : Nat} (hb : 2 ≤ b) (hu : 0 < u)
    (hr : r < b^k) (hs : s < b^l)
    (hvr : v = b^k * u + r) (hvs : v = b^l * u + s) : k = l := by
  apply Paper12.prefix_cell_unique hb hu
  · exact (cell_iff_append.mpr ⟨r, hr, hvr⟩)
  · exact (cell_iff_append.mpr ⟨s, hs, hvs⟩)

/-- Quotient and remainder recover the prefix and appended block. -/
theorem append_decomposition {b u v k r : Nat}
    (happ : r < b^k ∧ v = b^k * u + r) :
    v / b^k = u ∧ v % b^k = r := by
  have hcell : Cell b u v k := cell_iff_append.mpr ⟨r, happ⟩
  constructor
  · apply Nat.div_eq_of_lt_le
    · simpa [Nat.mul_comm] using hcell.1
    · simpa [Nat.add_mul, Nat.mul_comm, Nat.add_assoc] using hcell.2
  · rw [happ.2, Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt happ.1]

/-- Comparable pairs can be read directly from the quotient and remainder. -/
theorem primePrefix_iff_quotient_remainder {b u v : Nat} (hb : 2 ≤ b) :
    PrimePrefix b u v ↔
      Prime u ∧ Prime v ∧
        ∃ k, 0 < k ∧ v / b^k = u ∧ v % b^k < b^k := by
  constructor
  · intro h
    obtain ⟨hu, hv, k, r, hk, hr, hvr⟩ :=
      (primePrefix_iff_append hb).mp h
    obtain ⟨hq, _⟩ := append_decomposition (b := b) ⟨hr, hvr⟩
    exact ⟨hu, hv, k, hk, hq, Nat.mod_lt v (Nat.pow_pos (by omega))⟩
  · rintro ⟨hu, hv, k, hk, hq, hrem⟩
    apply (primePrefix_iff_append hb).mpr
    refine ⟨hu, hv, k, v % b^k, hk, hrem, ?_⟩
    have hdecomp := Nat.div_add_mod v (b^k)
    rw [hq] at hdecomp
    exact hdecomp.symm

/-- Appending twice composes by concatenating the two suffix blocks. -/
theorem append_compose {b u v w k l r s : Nat} (hb : 2 ≤ b)
    (h₁ : r < b^k ∧ v = b^k * u + r)
    (h₂ : s < b^l ∧ w = b^l * v + s) :
    b^l * r + s < b^(k + l) ∧
      w = b^(k + l) * u + (b^l * r + s) := by
  have hpow : 0 < b^l := Nat.pow_pos (by omega)
  have hsum : b^l * r + s < b^l * (r + 1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left h₂.1 (b^l * r)
  have hstep : r + 1 ≤ b^k := Nat.succ_le_of_lt h₁.1
  have hmul : b^l * (r + 1) ≤ b^l * b^k :=
    Nat.mul_le_mul_left (b^l) hstep
  constructor
  · calc
      b^l * r + s < b^l * (r + 1) := hsum
      _ ≤ b^l * b^k := hmul
      _ = b^(k + l) := by rw [Nat.pow_add]; ac_rfl
  · calc
      w = b^l * v + s := h₂.2
      _ = b^l * (b^k * u + r) + s := by rw [h₁.2]
      _ = b^l * (b^k * u) + (b^l * r + s) := by rw [Nat.mul_add]; ac_rfl
      _ = b^(k + l) * u + (b^l * r + s) := by rw [Nat.pow_add]; ac_rfl

/-- A zero appended block is exactly a pure radix-power extension. -/
theorem append_zero_iff {b u v k : Nat} (hb : 2 ≤ b) :
    (0 < b^k ∧ v = b^k * u + 0) ↔ v = b^k * u := by
  constructor
  · intro h
    simpa using h.2
  · intro h
    exact ⟨Nat.pow_pos (by omega), by simpa using h⟩

theorem properPrefix_ascends {b u v : Nat} (hb : 2 ≤ b)
    (h : ProperPrefix b u v) : u < v := by
  obtain ⟨k, hk, hcell⟩ := (properPrefix_iff_cell hb h.1).mp h
  have hpow : 1 < b^k := Nat.one_lt_pow (Nat.ne_of_gt hk) (by omega)
  have hmul : u < u * b^k := by
    have := Nat.mul_lt_mul_of_pos_left hpow h.1
    simpa using this
  exact Nat.lt_of_lt_of_le hmul hcell.1

theorem properPrefix_irrefl {b u : Nat} (h : ProperPrefix b u u) : False :=
  h.2.2 rfl

theorem properPrefix_trans {b u v w : Nat}
    (h₁ : ProperPrefix b u v) (h₂ : ProperPrefix b v w) :
    ProperPrefix b u w := by
  refine ⟨h₁.1, List.IsPrefix.trans h₁.2.1 h₂.2.1, ?_⟩
  intro huw
  have huv : (digitsBase b u).length < (digitsBase b v).length :=
    proper_digit_prefix_length_lt h₁.2.1 h₁.2.2
  have hvw : (digitsBase b v).length < (digitsBase b w).length :=
    proper_digit_prefix_length_lt h₂.2.1 h₂.2.2
  have huwlen : (digitsBase b u).length = (digitsBase b w).length :=
    congrArg List.length huw
  omega

theorem primePrefix_trans {b u v w : Nat}
    (h₁ : PrimePrefix b u v) (h₂ : PrimePrefix b v w) :
    PrimePrefix b u w := by
  exact ⟨h₁.1, h₂.2.1, properPrefix_trans h₁.2.2 h₂.2.2⟩

end PrimePrefix
