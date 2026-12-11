import Paper12.PrefixCells
import CrossBase.IntegerCells

namespace FermatPrefix

open Paper12
open CrossBase

/-!
# Finite binary Fermat-prefix cells

This module keeps the Fermat-prefix calculation in natural-number arithmetic.
The multiplier `2^j * p / 2^q` is represented by the numerator parameters
`j`, `p` and the denominator exponent `q`.  The finite block theorem below
uses the candidate cell inequalities directly and the normalized dyadic
corollary supplies those inequalities from elementary bounds.
-/

/-- The `n`th Fermat number. -/
def fermat (n : Nat) : Nat := 2 ^ (2 ^ n) + 1

/-- The numerator of `2^j * p * F_n`. -/
def fermatNumerator (j p n : Nat) : Nat := 2 ^ j * p * fermat n

/-- A binary index block of level `L`. -/
def indexBlock (L n : Nat) : Prop :=
  2 ^ L ≤ n ∧ n < 2 ^ (L + 1)

/-- The cross-multiplied integer cell for a rational Fermat output. -/
def fermatCell (j p q a n k : Nat) : Prop :=
  a * 2 ^ k * 2 ^ q ≤ fermatNumerator j p n ∧
    fermatNumerator j p n < (a + 1) * 2 ^ k * 2 ^ q

/-- A binary prefix hit by the rational multiplier `2^j * p / 2^q`. -/
def fermatPrefixHit (j p q n : Nat) : Prop :=
  ∃ k, fermatCell j p q n n k

/-- The dyadic candidate in the level-`L` index block. -/
def dyadicCandidate (p q L : Nat) : Nat := p * 2 ^ (L - q)

/-- The candidate cell used at a source index `n` in level `L`. -/
def candidateCell (j p q L n : Nat) : Prop :=
  fermatCell j p q (dyadicCandidate p q L) n (2 ^ n + j - L)

/-- The integer cell definition is exactly the binary prefix test after floor. -/
theorem fermatPrefixHit_iff_prefix {j p q n : Nat} (hn : 0 < n) :
    fermatPrefixHit j p q n ↔
      digitsBase 2 n <+: digitsBase 2
        (fermatNumerator j p n / 2 ^ q) := by
  unfold fermatPrefixHit fermatCell
  simpa [floorDiv] using
    (digits_prefix_floor_iff (b := 2) (a := n)
      (p := fermatNumerator j p n) (q := 2 ^ q) (by decide) hn
      (Nat.pow_pos (by decide))).symm

/-- A number in an index block has the corresponding binary word length. -/
private theorem digits_length_of_index_block {L n : Nat}
    (hn : indexBlock L n) :
    (digitsBase 2 n).length = L + 1 := by
  exact digits_length_of_block (a := 2) (m := L) (n := n) (by decide)
    (by simpa [indexBlock, inputBlock] using hn)

/-- Binary prefixes with the same block level have the same value. -/
private theorem equal_block_prefixes {L a b y : Nat}
    (ha : indexBlock L a) (hb : indexBlock L b)
    (hpa : digitsBase 2 a <+: digitsBase 2 y)
    (hpb : digitsBase 2 b <+: digitsBase 2 y) :
    a = b := by
  obtain ⟨as, has⟩ := hpa
  obtain ⟨bs, hbs⟩ := hpb
  have htake_a :
      (digitsBase 2 y).take (digitsBase 2 a).length = digitsBase 2 a := by
    rw [← has]
    exact List.take_left
  have htake_b :
      (digitsBase 2 y).take (digitsBase 2 b).length = digitsBase 2 b := by
    rw [← hbs]
    exact List.take_left
  have hablen : (digitsBase 2 a).length = (digitsBase 2 b).length := by
    rw [digits_length_of_index_block ha, digits_length_of_index_block hb]
  have hdigits : digitsBase 2 a = digitsBase 2 b := by
    calc
      digitsBase 2 a = (digitsBase 2 y).take (digitsBase 2 a).length :=
        htake_a.symm
      _ = (digitsBase 2 y).take (digitsBase 2 b).length := by rw [hablen]
      _ = digitsBase 2 b := htake_b
  have hvalue := congrArg (value 2) hdigits
  calc
    a = value 2 (digitsBase 2 a) := (digits_value (b := 2) (by decide) a).symm
    _ = value 2 (digitsBase 2 b) := hvalue
    _ = b := digits_value (b := 2) (by decide) b

/-- The normalized dyadic candidate lies in its claimed index block. -/
theorem dyadic_candidate_mem_block {p q L : Nat}
    (hqL : q ≤ L) (hp_low : 2 ^ q ≤ p) (hp_high : p < 2 ^ (q + 1)) :
    indexBlock L (dyadicCandidate p q L) := by
  unfold indexBlock dyadicCandidate
  have hpow : 2 ^ q * 2 ^ (L - q) = 2 ^ L := by
    rw [← Nat.pow_add]
    congr 1
    omega
  constructor
  · rw [← hpow]
    exact Nat.mul_le_mul_right _ hp_low
  · calc
      p * 2 ^ (L - q) < 2 ^ (q + 1) * 2 ^ (L - q) :=
        Nat.mul_lt_mul_of_pos_right hp_high (Nat.pow_pos (by decide))
      _ = 2 ^ (L + 1) := by
        rw [← Nat.pow_add]
        congr 1
        omega

/-- The candidate cell follows from the normalized dyadic bounds. -/
theorem candidate_cell_of_normalized {j p q L n : Nat}
    (hqL : q ≤ L) (hp_high : p < 2 ^ (q + 1))
    (hmargin : L + 1 ≤ 2 ^ n) :
    candidateCell j p q L n := by
  have hscale : L ≤ 2 ^ n + j := by omega
  have hpow_base :
      dyadicCandidate p q L * 2 ^ (2 ^ n + j - L) * 2 ^ q =
        2 ^ j * p * 2 ^ (2 ^ n) := by
    unfold dyadicCandidate
    calc
      (p * 2 ^ (L - q)) * 2 ^ (2 ^ n + j - L) * 2 ^ q =
          p * (2 ^ (L - q) * 2 ^ (2 ^ n + j - L) * 2 ^ q) := by
            ac_rfl
      _ = p * 2 ^ (2 ^ n + j) := by
        congr 1
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        omega
      _ = 2 ^ j * p * 2 ^ (2 ^ n) := by
        rw [Nat.pow_add]
        ac_rfl
  have hscaled :
      2 ^ j * p < 2 ^ (2 ^ n + j - L) * 2 ^ q := by
    have hpow_lt : 2 ^ j * p < 2 ^ (j + q + 1) := by
      calc
        2 ^ j * p < 2 ^ j * 2 ^ (q + 1) :=
          Nat.mul_lt_mul_of_pos_left hp_high (Nat.pow_pos (by decide))
        _ = 2 ^ (j + q + 1) := by
          rw [← Nat.pow_add]
          congr 1
    have hexp : j + q + 1 ≤ (2 ^ n + j - L) + q := by omega
    have hpow_le : 2 ^ (j + q + 1) ≤ 2 ^ ((2 ^ n + j - L) + q) :=
      Nat.pow_le_pow_right (by decide) hexp
    exact Nat.lt_of_lt_of_le hpow_lt (by
      rw [← Nat.pow_add]
      exact hpow_le)
  unfold candidateCell fermatCell fermatNumerator fermat
  constructor
  · rw [hpow_base]
    simp only [Nat.mul_add]
    omega
  · have hdecomp :
        2 ^ j * p * (2 ^ (2 ^ n) + 1) =
          dyadicCandidate p q L * 2 ^ (2 ^ n + j - L) * 2 ^ q + 2 ^ j * p := by
      simp [Nat.mul_add, hpow_base]
    have hupper :
        dyadicCandidate p q L * 2 ^ (2 ^ n + j - L) * 2 ^ q + 2 ^ j * p <
          dyadicCandidate p q L * 2 ^ (2 ^ n + j - L) * 2 ^ q +
            2 ^ (2 ^ n + j - L) * 2 ^ q :=
      Nat.add_lt_add_left hscaled _
    have hcell_upper :
        dyadicCandidate p q L * 2 ^ (2 ^ n + j - L) * 2 ^ q +
            2 ^ (2 ^ n + j - L) * 2 ^ q =
          (dyadicCandidate p q L + 1) * 2 ^ (2 ^ n + j - L) * 2 ^ q := by
      simp [Nat.add_mul]
    calc
      2 ^ j * p * (2 ^ (2 ^ n) + 1) =
          dyadicCandidate p q L * 2 ^ (2 ^ n + j - L) * 2 ^ q + 2 ^ j * p :=
        hdecomp
      _ < dyadicCandidate p q L * 2 ^ (2 ^ n + j - L) * 2 ^ q +
          2 ^ (2 ^ n + j - L) * 2 ^ q := hupper
      _ = (dyadicCandidate p q L + 1) * 2 ^ (2 ^ n + j - L) * 2 ^ q :=
        hcell_upper

/-- Exact one-hit law in a binary index block under the candidate cell tests. -/
theorem dyadic_block_hit_iff_of_candidate_cells {j p q L : Nat}
    (hqL : q ≤ L) (hp_low : 2 ^ q ≤ p) (hp_high : p < 2 ^ (q + 1))
    (hcells : ∀ n, indexBlock L n → candidateCell j p q L n) :
    ∀ n, indexBlock L n →
      (fermatPrefixHit j p q n ↔ n = dyadicCandidate p q L) := by
  intro n hn
  have hnpos : 0 < n := by
    have : 0 < 2 ^ L := Nat.pow_pos (by decide)
    exact Nat.lt_of_lt_of_le this hn.1
  have hcandidate := dyadic_candidate_mem_block hqL hp_low hp_high
  have htpos : 0 < dyadicCandidate p q L := by
    unfold dyadicCandidate
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  constructor
  · intro hhit
    have hn_prefix := (fermatPrefixHit_iff_prefix hnpos).mp hhit
    have ht_prefix :
        digitsBase 2 (dyadicCandidate p q L) <+:
          digitsBase 2 (fermatNumerator j p n / 2 ^ q) := by
      have hprefix := (digits_prefix_floor_iff
        (b := 2) (a := dyadicCandidate p q L)
        (p := fermatNumerator j p n) (q := 2 ^ q) (by decide) htpos
        (Nat.pow_pos (by decide))).mpr
        ⟨2 ^ n + j - L, hcells n hn⟩
      simpa [floorDiv] using hprefix
    exact equal_block_prefixes hn hcandidate hn_prefix ht_prefix
  · intro h
    subst n
    exact ⟨2 ^ (dyadicCandidate p q L) + j - L,
      hcells (dyadicCandidate p q L) hcandidate⟩

private theorem succ_le_two_pow (L : Nat) : L + 1 ≤ 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Nat.pow_succ]
      have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
      omega

/-- Normalized dyadic multipliers have one candidate hit in every late block. -/
theorem dyadic_block_hit_iff_of_normalized {j p q L : Nat}
    (hqL : q ≤ L) (hp_low : 2 ^ q ≤ p)
    (hp_high : p < 2 ^ (q + 1)) :
    ∀ n, indexBlock L n →
      (fermatPrefixHit j p q n ↔ n = dyadicCandidate p q L) := by
  apply dyadic_block_hit_iff_of_candidate_cells hqL hp_low hp_high
  intro n hn
  apply candidate_cell_of_normalized hqL hp_high
  have hLn : L ≤ n := by
    calc
      L ≤ L + 1 := by omega
      _ ≤ 2 ^ L := succ_le_two_pow L
      _ ≤ n := hn.1
  have hpow : 2 ^ L ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hLn
  exact Nat.le_trans (succ_le_two_pow L) hpow

end FermatPrefix
