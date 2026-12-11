import Paper12.PrefixCells
import PrimePrefix

/-!
# Bernoulli denominator prefix cells

This module isolates the finite, exact part of the Bernoulli-prefix note.
`phaseCell` is the integer-scaled form of the logarithmic phase interval.  A
positive rational multiplier is represented by `p / q`, and the denominator
prefix is represented by the positive integer `d`.  The two endpoint
inequalities retain the half-open convention exactly.

The denominator side uses the finite product suggested by von Staudt--Clausen.
The actual Bernoulli-number theorem and the density and equidistribution
arguments are documented in the accompanying README.  Here we prove the
support and periodicity identities that do not require analysis.
-/

namespace BernoulliPrefixes

open Paper12
open PrimePrefix

/-- The exact integer cell for multiplier `p / q` and suffix exponent `j`.

The inequalities are the cross-multiplied form of
`b^j ≤ (p / q) * n / d < (1 + 1 / d) * b^j`.
-/
def phaseCell (b d p q n j : Nat) : Prop :=
  d * b^j * q ≤ p * n ∧ p * n < (d + 1) * b^j * q

/-- There is some suffix exponent whose cell is hit. -/
def phaseHit (b d p q n : Nat) : Prop :=
  ∃ j, phaseCell b d p q n j

/-- A product on lists, kept local because the zero-dependency workspace does
not provide a multiplicative `List.prod` theorem. -/
def listProduct : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProduct xs

/-- The finite support in the von Staudt--Clausen denominator product.

For positive `n`, every prime satisfying `p - 1 ∣ 2 * n` lies below the
cutoff `2 * n + 2`, so this is a finite list with no omitted factors.
-/
def vonStaudtSupport (n : Nat) : List Nat :=
  (List.range (2 * n + 2)).filter
    (fun p => decide (Prime p ∧ p - 1 ∣ 2 * n))

/-- The finite product on the von Staudt--Clausen support. -/
def vonStaudtDenominator (n : Nat) : Nat :=
  listProduct (vonStaudtSupport n)

/-- A finite list of trial-division primes up to a cutoff. -/
def primesUpTo (y : Nat) : List Nat :=
  (List.range (y + 1)).filter (fun p => decide (Prime p))

/-- One factor of a truncated von Staudt--Clausen product. -/
def selectedFactor (p n : Nat) : Nat :=
  if p - 1 ∣ 2 * n then p else 1

/-- The von Staudt--Clausen product restricted to a finite prime list. -/
def truncatedDenominator (ps : List Nat) (n : Nat) : Nat :=
  listProduct (ps.map (fun p => selectedFactor p n))

/-- The period obtained by taking the least common multiple of the factors
`p - 1` in a finite prime list. -/
def truncationPeriod : List Nat → Nat
  | [] => 1
  | p :: ps => Nat.lcm (p - 1) (truncationPeriod ps)

/-- A cutoff version of the denominator product. -/
def truncatedVonStaudtDenominator (y n : Nat) : Nat :=
  truncatedDenominator (primesUpTo y) n

/-- The denominator inequalities are exactly the corresponding floor cell. -/
theorem phase_cell_iff_floor_cell {b d p q n j : Nat} (hq : 0 < q) :
    phaseCell b d p q n j ↔
      d * b^j ≤ floorDiv (p * n) q ∧
        floorDiv (p * n) q < (d + 1) * b^j := by
  unfold phaseCell floorDiv
  constructor
  · intro h
    exact ⟨(Nat.le_div_iff_mul_le hq).mpr h.1,
      (Nat.div_lt_iff_lt_mul hq).mpr h.2⟩
  · intro h
    exact ⟨(Nat.le_div_iff_mul_le hq).mp h.1,
      (Nat.div_lt_iff_lt_mul hq).mp h.2⟩

/-- The exact rational phase test is equivalent to the ordinary prefix test. -/
theorem phase_hit_iff_prefix {b d p q n : Nat} (hb : 2 ≤ b) (hd : 0 < d)
    (hq : 0 < q) :
    phaseHit b d p q n ↔
      digitsBase b d <+: digitsBase b (floorDiv (p * n) q) := by
  simpa [phaseHit, phaseCell] using
    (digits_prefix_floor_iff (b := b) (a := d) (p := p * n) (q := q)
      hb hd hq).symm

/-- The lower phase boundary is included. -/
theorem phase_cell_lower_boundary {b d p q n j : Nat}
    (hb : 0 < b) (hq : 0 < q)
    (heq : p * n = d * b^j * q) :
    phaseCell b d p q n j := by
  unfold phaseCell
  have hpow : 0 < b^j := Nat.pow_pos hb
  have hscale : 0 < b^j * q := Nat.mul_pos hpow hq
  constructor
  · omega
  · rw [heq]
    simpa [Nat.mul_assoc] using
      (Nat.mul_lt_mul_of_pos_right (show d < d + 1 by omega) hscale)

/-- The upper phase boundary is excluded. -/
theorem phase_cell_upper_boundary {b d p q n j : Nat}
    (heq : p * n = (d + 1) * b^j * q) :
    ¬ phaseCell b d p q n j := by
  intro h
  unfold phaseCell at h
  omega

/-- A fixed denominator and multiplier have at most one successful exponent. -/
theorem phase_cell_exponent_unique {b d p q n j k : Nat}
    (hb : 2 ≤ b) (hd : 0 < d) (hq : 0 < q)
    (hj : phaseCell b d p q n j) (hk : phaseCell b d p q n k) :
    j = k := by
  exact prefix_floor_cell_unique hb hd hq hj hk

/-- Membership in the finite von Staudt--Clausen support. -/
theorem mem_vonStaudtSupport_iff {n p : Nat} :
    p ∈ vonStaudtSupport n ↔
      p < 2 * n + 2 ∧ Prime p ∧ p - 1 ∣ 2 * n := by
  simp [vonStaudtSupport]

private theorem vonStaudt_prime_bound {n p : Nat} (hn : 0 < n)
    (hp : Prime p) (hd : p - 1 ∣ 2 * n) :
    p < 2 * n + 2 := by
  have hp2 : 2 ≤ p := prime_ge_two hp
  have hdpos : 0 < p - 1 := by omega
  have hdle : p - 1 ≤ 2 * n := Nat.le_of_dvd (by omega) hd
  omega

/-- For positive ranks, the support condition has no auxiliary cutoff. -/
theorem mem_vonStaudtSupport_iff_of_pos {n p : Nat} (hn : 0 < n) :
    p ∈ vonStaudtSupport n ↔ Prime p ∧ p - 1 ∣ 2 * n := by
  rw [mem_vonStaudtSupport_iff]
  constructor
  · rintro ⟨_, hp, hd⟩
    exact ⟨hp, hd⟩
  · rintro ⟨hp, hd⟩
    exact ⟨vonStaudt_prime_bound hn hp hd, hp, hd⟩

/-- Any listed factor divides the product of the list. -/
theorem listProduct_dvd_of_mem {p : Nat} {xs : List Nat} (h : p ∈ xs) :
    p ∣ listProduct xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨listProduct xs, by simp [listProduct]⟩
    · obtain ⟨k, hk⟩ := ih h
      refine ⟨x * k, ?_⟩
      simp only [listProduct]
      rw [hk]
      ac_rfl

private theorem six_dvd_listProduct_of_mem_two_three {xs : List Nat}
    (h2 : 2 ∈ xs) (h3 : 3 ∈ xs) :
    6 ∣ listProduct xs := by
  induction xs with
  | nil => simp at h2
  | cons x xs ih =>
    simp only [List.mem_cons] at h2 h3
    rcases h2 with h2 | h2
    · have hx : x = 2 := h2.symm
      subst x
      rcases h3 with h3 | h3
      · omega
      · obtain ⟨k, hk⟩ := listProduct_dvd_of_mem h3
        refine ⟨k, ?_⟩
        simp only [listProduct]
        rw [hk]
        calc
          2 * (3 * k) = (2 * 3) * k := (Nat.mul_assoc 2 3 k).symm
          _ = 6 * k := by rfl
    · rcases h3 with h3 | h3
      · have hx : x = 3 := h3.symm
        subst x
        obtain ⟨k, hk⟩ := listProduct_dvd_of_mem h2
        refine ⟨k, ?_⟩
        simp only [listProduct]
        rw [hk]
        calc
          3 * (2 * k) = (3 * 2) * k := (Nat.mul_assoc 3 2 k).symm
          _ = 6 * k := by rfl
      · obtain ⟨k, hk⟩ := ih h2 h3
        refine ⟨x * k, ?_⟩
        simp only [listProduct]
        rw [hk]
        ac_rfl

/-- The first two von Staudt--Clausen factors force divisibility by six. -/
theorem six_dvd_vonStaudtDenominator {n : Nat} (hn : 0 < n) :
    6 ∣ vonStaudtDenominator n := by
  apply six_dvd_listProduct_of_mem_two_three
  · apply (mem_vonStaudtSupport_iff_of_pos hn).mpr
    exact ⟨prime_two, by simp⟩
  · apply (mem_vonStaudtSupport_iff_of_pos hn).mpr
    exact ⟨prime_three, ⟨n, rfl⟩⟩

/-- Every factor `p - 1` in a finite support divides its lcm period. -/
theorem truncationPeriod_dvd {ps : List Nat} {p : Nat} (hp : p ∈ ps) :
    p - 1 ∣ truncationPeriod ps := by
  induction ps with
  | nil => simp at hp
  | cons x ps ih =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Nat.dvd_lcm_left (p - 1) (truncationPeriod ps)
    · exact Nat.dvd_trans (ih hp) (Nat.dvd_lcm_right (x - 1) (truncationPeriod ps))

private theorem selectedFactor_period {p q n : Nat} (hq : p - 1 ∣ q) :
    selectedFactor p (n + q) = selectedFactor p n := by
  have h2q : p - 1 ∣ 2 * q := by
    obtain ⟨k, hk⟩ := hq
    refine ⟨2 * k, ?_⟩
    rw [hk]
    ac_rfl
  have hiff : p - 1 ∣ 2 * n ↔ p - 1 ∣ 2 * (n + q) := by
    simpa [Nat.mul_add] using (Nat.dvd_add_iff_left h2q)
  unfold selectedFactor
  by_cases h : p - 1 ∣ 2 * n
  · have h' : p - 1 ∣ 2 * (n + q) := hiff.mp h
    simp [h, h']
  · have h' : ¬ p - 1 ∣ 2 * (n + q) := by
      intro h'
      exact h (hiff.mpr h')
    simp [h, h']

/-- A finite truncated denominator is periodic whenever the cutoff period is
divisible by every `p - 1` in its support. -/
theorem truncatedDenominator_period_of_dvd {ps : List Nat} {q n : Nat}
    (hq : ∀ p ∈ ps, p - 1 ∣ q) :
    truncatedDenominator ps (n + q) = truncatedDenominator ps n := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp : p - 1 ∣ q := hq p (by simp)
    have htail : ∀ r ∈ ps, r - 1 ∣ q := by
      intro r hr
      exact hq r (by simp [hr])
    have htailEq :
        listProduct (ps.map (fun r => selectedFactor r (n + q))) =
          listProduct (ps.map (fun r => selectedFactor r n)) := by
      simpa [truncatedDenominator] using ih htail
    simp only [truncatedDenominator, List.map, listProduct]
    rw [selectedFactor_period hp, htailEq]

/-- The lcm period makes every finite truncation periodic. -/
theorem truncatedDenominator_period (ps : List Nat) (n : Nat) :
    truncatedDenominator ps (n + truncationPeriod ps) =
      truncatedDenominator ps n := by
  apply truncatedDenominator_period_of_dvd
  intro p hp
  exact truncationPeriod_dvd hp

/-- The prime-cutoff product has the advertised finite period. -/
theorem truncatedVonStaudt_period (y n : Nat) :
    truncatedVonStaudtDenominator y (n + truncationPeriod (primesUpTo y)) =
      truncatedVonStaudtDenominator y n := by
  exact truncatedDenominator_period (primesUpTo y) n

/-- The first low-rank products are the familiar von Staudt--Clausen values. -/
theorem vonStaudtDenominator_one : vonStaudtDenominator 1 = 6 := by decide

theorem vonStaudtDenominator_two : vonStaudtDenominator 2 = 30 := by decide

theorem vonStaudtDenominator_three : vonStaudtDenominator 3 = 42 := by decide

theorem vonStaudtDenominator_four : vonStaudtDenominator 4 = 30 := by decide

theorem vonStaudtDenominator_five : vonStaudtDenominator 5 = 66 := by decide

theorem vonStaudtDenominator_six : vonStaudtDenominator 6 = 2730 := by decide

end BernoulliPrefixes
