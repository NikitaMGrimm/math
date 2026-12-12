import Std

namespace ReversalMidpointSquares

/-!
The definitions in this file use integer arithmetic for fixed-width radix
words.  In particular, a prefix cell is half-open at its upper endpoint.

The decimal obstruction theorem formalizes the finite arithmetic boundary that
remains after the asymptotic midpoint reduction in
`notes/reversal-midpoint-squares.md`.  The odd-length family comes from the
explicit `4 ∣ b` construction in `notes/reversal-endpoint-prefixes.md`.
The module does not claim a solution of the global A059795 problem.
-/

/-- Reverse `n` after padding it to exactly `width` base-`b` digits. -/
def reverseFixed (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, n =>
      (n % b) * b^width + reverseFixed b width (n / b)

/-- Delete exactly `width` base-`b` suffix positions from `n`. -/
def prefixValue (b width n : Nat) : Nat := n / b^width

/-- The half-open integer cell with prefix `a` and suffix width `width`. -/
def prefixCell (b width a n : Nat) : Prop :=
  a * b^width ≤ n ∧ n < (a + 1) * b^width

/-- For a square with `2 * width` digits, its leading `width` digits are the fixed-width reversal. -/
def squareReversalPrefix (b width n : Nat) : Prop :=
  prefixValue b width (n^2) = reverseFixed b width n

/-- A fixed-width word is a palindrome when its padded reversal has the same value. -/
def PaddedPalindrome (b width a : Nat) : Prop :=
  reverseFixed b width a = a

/-- Exact division test for a half-open integer cell. -/
theorem div_eq_iff_half_open_cell {d a n : Nat} (hd : 0 < d) :
    n / d = a ↔ a * d ≤ n ∧ n < (a + 1) * d := by
  constructor
  · intro h
    have hlow : a ≤ n / d := by omega
    have hhigh : n / d < a + 1 := by omega
    exact ⟨(Nat.le_div_iff_mul_le hd).mp hlow,
      (Nat.div_lt_iff_lt_mul hd).mp hhigh⟩
  · intro h
    exact Nat.div_eq_of_lt_le h.1 h.2

/-- The square-prefix test uses the same half-open cell convention. -/
theorem square_prefix_cell_iff {b width a n : Nat} (hb : 0 < b) :
    prefixValue b width (n^2) = a ↔ prefixCell b width a (n^2) := by
  exact div_eq_iff_half_open_cell (Nat.pow_pos hb)

/-- Exact integer-cell form of the reversal-square prefix condition. -/
theorem square_reversal_prefix_cell_iff {b width n : Nat} (hb : 0 < b) :
    squareReversalPrefix b width n ↔
      prefixCell b width (reverseFixed b width n) (n^2) := by
  exact square_prefix_cell_iff hb

/-- The lower endpoint belongs to its prefix cell. -/
theorem prefixCell_lower_endpoint {b width a : Nat} (hb : 0 < b) :
    prefixCell b width a (a * b^width) := by
  constructor
  · exact Nat.le_refl _
  · rw [Nat.add_mul]
    have hpos : 0 < b^width := Nat.pow_pos hb
    simp only [Nat.one_mul]
    omega

/-- The upper endpoint belongs to the next cell and is excluded from the current one. -/
theorem prefixCell_upper_endpoint {b width a : Nat} :
    ¬ prefixCell b width a ((a + 1) * b^width) := by
  intro h
  exact Nat.lt_irrefl _ h.2

/-- Reverse a concatenation of a high block and a low block. -/
theorem reverseFixed_block {b low high a c : Nat} (hb : 0 < b) (hc : c < b^low) :
    reverseFixed b (high + low) (a * b^low + c) =
      reverseFixed b low c * b^high + reverseFixed b high a := by
  induction low generalizing high a c with
  | zero =>
    have hc0 : c = 0 := by simpa using hc
    subst c
    simp [reverseFixed]
  | succ low ih =>
    have hcdiv : c / b < b^low := by
      apply (Nat.div_lt_iff_lt_mul hb).2
      simpa [Nat.pow_succ] using hc
    have hhigh : a * b^(low + 1) = b * (a * b^low) := by
      rw [Nat.pow_succ]
      ac_rfl
    have hmod : (a * b^(low + 1) + c) % b = c % b := by
      rw [hhigh, Nat.mul_add_mod]
    have hdiv : (a * b^(low + 1) + c) / b = a * b^low + c / b := by
      rw [hhigh, Nat.mul_add_div]
      exact hb
    have hrec := ih (high := high) (a := a) (c := c / b) hcdiv
    have hwidth : high + (low + 1) = (high + low) + 1 := by omega
    rw [hwidth]
    simp only [reverseFixed]
    rw [hmod, hdiv, hrec]
    rw [Nat.pow_add, Nat.add_mul]
    ac_rfl

private theorem reverseFixed_single_digit {b width d : Nat} (hd : d < b) (hw : 0 < width) :
    reverseFixed b width d = d * b^(width - 1) := by
  cases width with
  | zero => omega
  | succ width =>
    have hzero : reverseFixed b width 0 = 0 := by
      induction width <;> simp [reverseFixed, *]
    simp [reverseFixed, Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd, hzero]

private theorem complement_split {b B n : Nat}
    (hb : 1 ≤ b) (hB : 0 < B) (hn : n < B * b) :
    B * b - 1 - n = (b - 1 - n % b) + b * (B - 1 - n / b) := by
  have hbpos : 0 < b := by omega
  have hr : n % b < b := Nat.mod_lt n hbpos
  have hq : n / b < B := by
    apply (Nat.div_lt_iff_lt_mul hbpos).2
    simpa [Nat.mul_comm] using hn
  have hrle : n % b ≤ b - 1 := Nat.le_sub_one_of_lt hr
  have hqle : n / b ≤ B - 1 := Nat.le_sub_one_of_lt hq
  have hrcomp : b - 1 - n % b + n % b = b - 1 := Nat.sub_add_cancel hrle
  have hqcomp : B - 1 - n / b + n / b = B - 1 := Nat.sub_add_cancel hqle
  have hmulq : b * (B - 1 - n / b) + b * (n / b) = b * (B - 1) := by
    rw [← Nat.mul_add, hqcomp]
  have hbase : (b - 1) + b * (B - 1) = B * b - 1 := by
    calc
      (b - 1) + b * (B - 1) = (b - 1) + (b * B - b) := by
        rw [Nat.mul_sub_left_distrib]
        simp
      _ = b * B - b + (b - 1) := by ac_rfl
      _ = b * B - 1 := by
        apply Nat.sub_add_sub_cancel
        · simpa using Nat.mul_le_mul_left b (show 1 ≤ B by omega)
        · omega
      _ = B * b - 1 := by rw [Nat.mul_comm]
  have hdecomp : b * (n / b) + n % b = n := Nat.div_add_mod n b
  have hbound : n ≤ B * b - 1 := Nat.le_sub_one_of_lt hn
  have hsum : ((b - 1 - n % b) + b * (B - 1 - n / b)) + n = B * b - 1 := by
    calc
      ((b - 1 - n % b) + b * (B - 1 - n / b)) + n =
          ((b - 1 - n % b) + b * (B - 1 - n / b)) +
            (b * (n / b) + n % b) := by rw [hdecomp]
      _ = (b - 1 - n % b + n % b) +
            (b * (B - 1 - n / b) + b * (n / b)) := by ac_rfl
      _ = (b - 1) + b * (B - 1) := by rw [hrcomp, hmulq]
      _ = B * b - 1 := hbase
  exact (Nat.sub_eq_iff_eq_add hbound).2 hsum.symm

private theorem complement_split_mod {b B n : Nat}
    (hb : 1 ≤ b) (hB : 0 < B) (hn : n < B * b) :
    (B * b - 1 - n) % b = b - 1 - n % b := by
  rw [complement_split hb hB hn]
  have hr : n % b < b := Nat.mod_lt n (by omega)
  have hcomp : b - 1 - n % b < b := by omega
  simp [Nat.add_mod, Nat.mod_eq_of_lt hcomp]

private theorem complement_split_div {b B n : Nat}
    (hb : 1 ≤ b) (hB : 0 < B) (hn : n < B * b) :
    (B * b - 1 - n) / b = B - 1 - n / b := by
  rw [complement_split hb hB hn]
  have hr : n % b < b := Nat.mod_lt n (by omega)
  have hcomp : b - 1 - n % b < b := by omega
  rw [Nat.add_mul_div_left _ _ (by omega)]
  rw [Nat.div_eq_of_lt hcomp]
  simp

/-- A fixed-width padded reversal stays inside its width cell. -/
theorem reverseFixed_lt_pow {b width n : Nat} (hb : 0 < b) (hn : n < b^width) :
    reverseFixed b width n < b^width := by
  induction width generalizing n with
  | zero =>
    simp [reverseFixed] at hn ⊢
  | succ width ih =>
    have hq : n / b < b^width := by
      apply (Nat.div_lt_iff_lt_mul hb).2
      simpa [Nat.pow_succ] using hn
    have hrec := ih hq
    have hr : n % b < b := Nat.mod_lt n hb
    have hmul : n % b * b^width + b^width ≤ b^width * b := by
      calc
        n % b * b^width + b^width = (n % b + 1) * b^width := by simp [Nat.add_mul]
        _ ≤ b * b^width := Nat.mul_le_mul_right (b^width) (by omega)
        _ = b^width * b := by rw [Nat.mul_comm]
    simp only [reverseFixed, Nat.pow_succ]
    omega

/- The padded reversal is an involution on words that fit the requested width. -/
theorem reverseFixed_involutive {b width n : Nat} (hb : 0 < b) (hn : n < b^width) :
    reverseFixed b width (reverseFixed b width n) = n := by
  induction width generalizing n with
  | zero =>
    simp [reverseFixed] at hn ⊢
    omega
  | succ width ih =>
    let q := n / b
    let r := n % b
    have hq : q < b^width := by
      apply (Nat.div_lt_iff_lt_mul hb).2
      simpa [q, Nat.pow_succ, Nat.mul_comm] using hn
    have hr : r < b := Nat.mod_lt n hb
    have hdecomp : n = q * b + r := by
      dsimp [q, r]
      calc
        n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
        _ = (n / b) * b + n % b := by rw [Nat.mul_comm]
    have hrevq : reverseFixed b width q < b^width := reverseFixed_lt_pow hb hq
    have hfirst := reverseFixed_block hb (by simpa using hr)
      (low := 1) (high := width) (a := q) (c := r)
    have hsecond := reverseFixed_block hb hrevq (low := width) (high := 1)
      (a := r) (c := reverseFixed b width q)
    have hone : reverseFixed b 1 r = r := by
      simp [reverseFixed, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]
    have hwidth : width + 1 = 1 + width := by omega
    have hfirst' : reverseFixed b (width + 1) n =
        reverseFixed b 1 r * b^width + reverseFixed b width q := by
      calc
        reverseFixed b (width + 1) n =
            reverseFixed b (width + 1) (q * b + r) := by rw [hdecomp]
        _ = reverseFixed b 1 r * b^width + reverseFixed b width q := by
          simpa [Nat.pow_one] using hfirst
    have hsecond' : reverseFixed b (width + 1)
        (r * b^width + reverseFixed b width q) =
        reverseFixed b width (reverseFixed b width q) * b^1 +
          reverseFixed b 1 r := by
      simpa [hwidth] using hsecond
    calc
      reverseFixed b (width + 1) (reverseFixed b (width + 1) n) =
          reverseFixed b (width + 1)
            (reverseFixed b 1 r * b^width + reverseFixed b width q) := by
        rw [hfirst']
      _ = reverseFixed b (width + 1)
            (r * b^width + reverseFixed b width q) := by rw [hone]
      _ = reverseFixed b width (reverseFixed b width q) * b^1 +
            reverseFixed b 1 r := hsecond'
      _ = q * b^1 + reverseFixed b 1 r := by rw [ih hq]
      _ = n := by simp [hone, Nat.pow_one, hdecomp]

private theorem complement_block {b B r v : Nat}
    (hb : 1 ≤ b) (hB : 0 < B) (hr : r < b) (hv : v < B) :
    (b - 1 - r) * B + (B - 1 - v) = B * b - 1 - (r * B + v) := by
  have hrle : r ≤ b - 1 := Nat.le_sub_one_of_lt hr
  have hvle : v ≤ B - 1 := Nat.le_sub_one_of_lt hv
  have hmul : r * B + B ≤ b * B := by
    calc
      r * B + B = (r + 1) * B := by simp [Nat.add_mul]
      _ ≤ b * B := Nat.mul_le_mul_right B (by omega)
  have hlt : r * B + v < B * b := by
    have hlt' : r * B + v < b * B := by omega
    simpa [Nat.mul_comm] using hlt'
  have hsum : r * B + v ≤ B * b - 1 := Nat.le_sub_one_of_lt hlt
  have hrcomp : (b - 1 - r) + r = b - 1 := Nat.sub_add_cancel hrle
  have hvcomp : (B - 1 - v) + v = B - 1 := Nat.sub_add_cancel hvle
  have hmul_block : (b - 1 - r) * B + r * B = (b - 1) * B := by
    rw [← Nat.add_mul, hrcomp]
  have hbase : (b - 1) * B + (B - 1) = B * b - 1 := by
    calc
      (b - 1) * B + (B - 1) = (b * B - B) + (B - 1) := by
        rw [Nat.sub_mul]
        simp
      _ = b * B - 1 := by
        apply Nat.sub_add_sub_cancel
        · simpa using Nat.mul_le_mul_right B hb
        · exact Nat.le_trans (by omega) hB
      _ = B * b - 1 := by rw [Nat.mul_comm]
  have hsum_eq :
      ((b - 1 - r) * B + (B - 1 - v)) + (r * B + v) =
        (b - 1) * B + (B - 1) := by
    calc
      ((b - 1 - r) * B + (B - 1 - v)) + (r * B + v) =
          ((b - 1 - r) * B + r * B) + ((B - 1 - v) + v) := by ac_rfl
      _ = (b - 1) * B + (B - 1) := by rw [hmul_block, hvcomp]
  have hsub : B * b - 1 - (r * B + v) =
      (b - 1 - r) * B + (B - 1 - v) := (Nat.sub_eq_iff_eq_add hsum).2 (by
    calc
      B * b - 1 = (b - 1) * B + (B - 1) := hbase.symm
      _ = ((b - 1 - r) * B + (B - 1 - v)) + (r * B + v) := hsum_eq.symm)
  exact hsub.symm

/-- Complementing every digit commutes with fixed-width padded reversal. -/
theorem reverseFixed_complement {b width n : Nat} (hb : 2 ≤ b) (hn : n < b^width) :
    reverseFixed b width (b^width - 1 - n) =
      b^width - 1 - reverseFixed b width n := by
  induction width generalizing n with
  | zero =>
    simp [reverseFixed] at hn ⊢
  | succ width ih =>
    have hbpos : 0 < b := by omega
    have hBpos : 0 < b^width := Nat.pow_pos hbpos
    have hnlt : n < b^width * b := by simpa [Nat.pow_succ] using hn
    have hq : n / b < b^width := by
      apply (Nat.div_lt_iff_lt_mul hbpos).2
      simpa [Nat.mul_comm] using hnlt
    have hrec := ih hq
    have hmod := complement_split_mod (b := b) (B := b^width) (n := n) (by omega) hBpos hnlt
    have hdiv := complement_split_div (b := b) (B := b^width) (n := n) (by omega) hBpos hnlt
    have hrev := reverseFixed_lt_pow hbpos hq
    simp only [Nat.pow_succ, reverseFixed]
    rw [hmod, hdiv, hrec]
    exact complement_block (by omega) hBpos (Nat.mod_lt n hbpos) hrev

private theorem family_decomp_rep (c u : Nat) :
    ((c+c)*u^2 + (c+c)*u + c)^2 =
      (c*u^2 + (c+c)*u + (c+c)) * ((c+c+c+c)*u^2) +
        ((c+c+c+c)*c*u + c^2) := by
  simp [Nat.pow_two, Nat.add_mul, Nat.mul_add]
  ac_rfl

private theorem family_decomp (c u : Nat) :
    ((2*c)*u^2 + (2*c)*u + c)^2 =
      (c*u^2 + 2*c*u + 2*c) * (4*c*u^2) + (4*c^2*u + c^2) := by
  have h2 : 2*c = c+c := by omega
  have h4 : 4*c = c+c+c+c := by omega
  have h4square : 4*c^2 = (c+c+c+c)*c := by
    calc
      4*c^2 = (4*c)*c := by simp [Nat.pow_two, Nat.mul_assoc]
      _ = (c+c+c+c)*c := by rw [h4]
  have h := family_decomp_rep c u
  rw [h4square]
  simpa [h2, h4, Nat.pow_two, Nat.mul_assoc] using h

private theorem family_remainder_bounds {c u : Nat} (hc : 0 < c) (hcu : 4*c ≤ u) :
    0 < 4*c^2*u+c^2 ∧ 4*c^2*u+c^2 < 4*c*u^2 := by
  have hc2 : 0 < c^2 := Nat.pow_pos hc
  have hu : 0 < u := by omega
  have hcl : c ≤ u := by omega
  have hmul : 4*c*u ≤ u*u := by
    have := Nat.mul_le_mul_right u hcu
    simpa [Nat.mul_assoc] using this
  have hsmall' : 4*c*u+c < 4*(u*u) := by
    have huu : u ≤ u*u := by
      have := Nat.mul_le_mul_right u (show 1 ≤ u by omega)
      simpa using this
    omega
  have hsmall : 4*c*u+c < 4*u^2 := by simpa [Nat.pow_two] using hsmall'
  have hmulc := Nat.mul_lt_mul_of_pos_left hsmall hc
  constructor
  · omega
  · simpa [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.pow_two] using hmulc

private theorem family_width_bounds {c u t : Nat} (hc : 0 < c) (hcu : 4*c ≤ u)
    (hu_eq : u = (4*c)^t) :
    (4*c)^(2*t) ≤ (2*c)*u^2 + (2*c)*u+c ∧
      (2*c)*u^2 + (2*c)*u+c < (4*c)^(2*t+1) := by
  have hu : 0 < u := by omega
  have hpow2 : u^2 = (4*c)^(2*t) := by
    rw [hu_eq, show 2*t=t+t by omega, Nat.pow_add, Nat.pow_two]
  have hlow : u^2 ≤ (2*c)*u^2 + (2*c)*u+c := by
    have hcoef : 1 ≤ 2*c := by omega
    have h := Nat.mul_le_mul_right (u^2) hcoef
    omega
  have hu_one : 1 ≤ u := by omega
  have hu_lt : u < u*u := by
    have h := Nat.mul_lt_mul_of_pos_right (show 1 < u by omega) hu
    simpa using h
  have htwou : 2*u < 2*(u*u) := by
    have h := Nat.mul_lt_mul_of_pos_left hu_lt (by decide : 0 < 2)
    exact h
  have hsmall : 2*(u*u)+2*u+1 < 4*(u*u) := by omega
  have hupper := Nat.mul_lt_mul_of_pos_left hsmall hc
  have hden : (4*c)^(2*t+1) = (4*c)*u^2 := by
    rw [Nat.pow_succ]
    rw [hpow2]
    ac_rfl
  constructor
  · simpa [hpow2] using hlow
  · rw [hden]
    simpa [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.pow_two] using hupper

private theorem family_square_prefix {c u t : Nat} (hc : 0 < c) (hcu : 4*c ≤ u)
    (hu_eq : u = (4*c)^t) :
    ((2*c)*u^2 + (2*c)*u+c)^2 / (4*c)^(2*t+1) =
      c*u^2 + 2*c*u + 2*c := by
  have hdecomp := family_decomp c u
  have hrem := family_remainder_bounds hc hcu
  have hrem_hi := hrem.2
  have hpow2 : u^2 = (4*c)^(2*t) := by
    rw [hu_eq, show 2*t=t+t by omega, Nat.pow_add, Nat.pow_two]
  have hden : (4*c)^(2*t+1) = (4*c)*u^2 := by
    rw [Nat.pow_succ, hpow2]
    ac_rfl
  rw [hden]
  apply Nat.div_eq_of_lt_le
  · rw [hdecomp]
    omega
  · rw [hdecomp]
    have hstep := Nat.add_lt_add_left hrem_hi
      ((c*u^2 + 2*c*u + 2*c) * (4*c*u^2))
    simpa [Nat.add_mul] using hstep

private theorem family_reversal {c t : Nat} (hc : 0 < c) (ht : 0 < t) :
    reverseFixed (4*c) (2*t+1)
      ((2*c) * ((4*c)^t)^2 + (2*c) * (4*c)^t + c) =
      c * ((4*c)^t)^2 + (2*c) * (4*c)^t + (2*c) := by
  let b := 4*c
  let u := b^t
  have hb : 0 < b := by dsimp [b]; omega
  have hc_digit : c < b := by dsimp [b]; omega
  have h2c_digit : 2*c < b := by dsimp [b]; omega
  have hct : c < b^t := by
    have hpow : b ≤ b^t := by
      simpa using Nat.pow_le_pow_right hb ht
    dsimp [b] at hpow ⊢
    omega
  have hblock := reverseFixed_block hb hct (low := t) (high := t+1)
    (a := 2*c*u + 2*c) (c := c)
  have hs : reverseFixed b t c = c * b^(t-1) := reverseFixed_single_digit hc_digit ht
  have htwo : reverseFixed b (t+1) (2*c * b^t + 2*c) = 2*c*b^t+2*c := by
    have hblock2 := reverseFixed_block hb (show 2*c < b^t by
      have hpow : b ≤ b^t := by
        simpa using Nat.pow_le_pow_right hb ht
      dsimp [b] at hpow ⊢
      omega) (low := t) (high := 1) (a := 2*c) (c := 2*c)
    have hst := reverseFixed_single_digit (b := b) (width := t) h2c_digit ht
    have hone : reverseFixed b 1 (2*c) = 2*c := by
      simp [reverseFixed, Nat.mod_eq_of_lt h2c_digit, Nat.div_eq_of_lt h2c_digit]
    rw [show 1+t=t+1 by omega] at hblock2
    rw [hblock2, hst, hone]
    have hstep : b^(t-1) * b = b^t := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    simp only [Nat.pow_one]
    calc
      2 * c * b ^ (t - 1) * b + 2 * c =
          2 * c * (b ^ (t - 1) * b) + 2 * c := by ac_rfl
      _ = 2 * c * b^t + 2 * c := by rw [hstep]
  have hpow : b^(t-1) * b^(t+1) = b^(2*t) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hnform :
      (2*c*b^t + 2*c)*b^t+c = 2*c*(b^t)^2 + 2*c*b^t+c := by
    simp only [Nat.add_mul, Nat.pow_two]
    ac_rfl
  dsimp [u] at hblock
  change reverseFixed b (2*t+1) ((2*c)*(b^t)^2 + (2*c)*b^t+c) =
    c*(b^t)^2 + (2*c)*b^t + (2*c)
  rw [show 2*t+1=t+1+t by omega, ← hnform, hblock, hs, htwo]
  calc
    c * b ^ (t - 1) * b ^ (t + 1) + (2 * c * b ^ t + 2 * c) =
        c * (b ^ (t - 1) * b ^ (t + 1)) + (2 * c * b ^ t + 2 * c) := by ac_rfl
    _ = c * b^(2*t) + (2 * c * b ^ t + 2 * c) := by rw [hpow]
    _ = c * (b^t)^2 + 2 * c * b ^ t + 2 * c := by
      have hpow2 : b^(2*t) = (b^t)^2 := by
        rw [show 2*t=t+t by omega, Nat.pow_add, Nat.pow_two]
      rw [hpow2, Nat.add_assoc]

private theorem family_nonpalindromic {c t : Nat} (hc : 0 < c) (ht : 0 < t) :
    c * ((4*c)^t)^2 + (2*c) * (4*c)^t + (2*c) ≠
      (2*c) * ((4*c)^t)^2 + (2*c) * (4*c)^t + c := by
  let u := (4*c)^t
  have hu : 0 < u := by
    dsimp [u]
    exact Nat.pow_pos (by omega)
  have hb : 0 < 4*c := by omega
  have hu_gt : 1 < u := by
    have hpow : 4*c ≤ u := by
      have := Nat.pow_le_pow_right hb ht
      simpa [u] using this
    omega
  have hstrong : c < c*u^2 := by
    have hu2one : 1 < u^2 := by
      have := Nat.mul_self_lt_mul_self hu_gt
      simpa [Nat.pow_two] using this
    have hmul := Nat.mul_lt_mul_of_pos_left hu2one hc
    simpa using hmul
  dsimp [u] at hstrong ⊢
  have h2lead :
      c*((4*c)^t)^2 + c*((4*c)^t)^2 = (2*c)*((4*c)^t)^2 := by
    calc
      c*((4*c)^t)^2 + c*((4*c)^t)^2 = 2*(c*((4*c)^t)^2) := by rw [Nat.two_mul]
      _ = (2*c)*((4*c)^t)^2 := by ac_rfl
  have hlt :
      c * ((4*c)^t)^2 + (2*c) * (4*c)^t + (2*c) <
        (2*c) * ((4*c)^t)^2 + (2*c) * (4*c)^t + c := by
    omega
  intro h
  omega

/-- Input and reversed prefix for the odd-length family in every base `4 * c`. -/
def fourMultipleInput (c t : Nat) : Nat :=
  (2*c) * ((4*c)^t)^2 + (2*c) * (4*c)^t + c

def fourMultipleReversal (c t : Nat) : Nat :=
  c * ((4*c)^t)^2 + (2*c) * (4*c)^t + (2*c)

/-- The family input has terminal digit `c` in base `4 * c`. -/
theorem fourMultipleInput_mod {c t : Nat} (hc : 0 < c) (ht : 0 < t) :
    fourMultipleInput c t % (4*c) = c := by
  let b := 4*c
  let u := b^t
  have hb : 0 < b := by dsimp [b]; omega
  have hu : u = b * b^(t-1) := by
    dsimp [u]
    calc
      b^t = b^(t-1+1) := by congr 1 <;> omega
      _ = b^(t-1) * b := by rw [Nat.pow_succ]
      _ = b * b^(t-1) := by ac_rfl
  have hc_lt : c < b := by dsimp [b]; omega
  dsimp [fourMultipleInput]
  change ((2*c) * u^2 + (2*c)*u+c) % b = c
  have hfirst : ((2*c)*u^2) % b = 0 := by
    rw [hu]
    simp [Nat.pow_two, Nat.mul_mod]
  have hsecond : ((2*c)*u) % b = 0 := by
    rw [hu]
    simp [Nat.mul_mod]
  simp [Nat.add_mod, hfirst, hsecond, Nat.mod_eq_of_lt hc_lt]

/--
For every positive `c` and `t`, this gives a nonpalindromic square hit of
width `2 * t + 1` in base `4 * c`.  The quotient is an exact half-open
prefix-cell witness, with the displayed remainder strictly below the cell
width.
-/
theorem fourMultiple_square_hit {c t : Nat} (hc : 0 < c) (ht : 0 < t) :
    (4*c)^(2*t) ≤ fourMultipleInput c t ∧
      fourMultipleInput c t < (4*c)^(2*t+1) ∧
      reverseFixed (4*c) (2*t+1) (fourMultipleInput c t) = fourMultipleReversal c t ∧
      prefixValue (4*c) (2*t+1) ((fourMultipleInput c t)^2) = fourMultipleReversal c t ∧
      fourMultipleInput c t % (4*c) = c ∧
      fourMultipleReversal c t ≠ fourMultipleInput c t := by
  have hb : 0 < 4*c := by omega
  have hcu : 4*c ≤ (4*c)^t := by
    have h := Nat.pow_le_pow_right hb ht
    simpa using h
  have hwidth := family_width_bounds hc hcu (by rfl : (4*c)^t = (4*c)^t)
  have hrev := family_reversal hc ht
  have hprefix := family_square_prefix hc hcu (by rfl : (4*c)^t = (4*c)^t)
  have hmod := fourMultipleInput_mod hc ht
  have hneq := family_nonpalindromic hc ht
  dsimp [fourMultipleInput, fourMultipleReversal]
  refine ⟨hwidth.1, hwidth.2, ?_, ?_, hmod, hneq⟩
  · exact hrev
  · simpa [prefixValue] using hprefix

theorem decimal_two_square_window_empty {a : Nat} :
    ¬ (5200 ≤ a^2 ∧ a^2 < 5300) := by
  intro h
  have hlow : 5200 ≤ a * a := by simpa [Nat.pow_two] using h.1
  have hhigh : a * a < 5300 := by simpa [Nat.pow_two] using h.2
  have hupper : a ≤ 72 := by
    apply Nat.le_of_not_gt
    intro hnot
    have ha : 73 ≤ a := by omega
    have hsquare : 5329 ≤ a * a := by
      have hsquare := Nat.mul_self_le_mul_self ha
      simpa using hsquare
    omega
  have hlower : 73 ≤ a := by
    apply Nat.le_of_not_gt
    intro hnot
    have ha : a ≤ 72 := by omega
    have hsquare : a * a ≤ 5184 := by
      have hsquare := Nat.mul_self_le_mul_self ha
      simpa using hsquare
    omega
  omega

theorem decimal_three_square_window_iff {a : Nat} :
    52000 ≤ a^2 ∧ a^2 < 53000 ↔ a = 229 ∨ a = 230 := by
  constructor
  · intro h
    have hlow : 52000 ≤ a * a := by simpa [Nat.pow_two] using h.1
    have hhigh : a * a < 53000 := by simpa [Nat.pow_two] using h.2
    have hlower : 229 ≤ a := by
      apply Nat.le_of_not_gt
      intro hnot
      have ha : a ≤ 228 := by omega
      have hsquare : a * a ≤ 51984 := by
        have hsquare := Nat.mul_self_le_mul_self ha
        simpa using hsquare
      omega
    have hupper : a ≤ 230 := by
      apply Nat.le_of_not_gt
      intro hnot
      have ha : 231 ≤ a := by omega
      have hsquare : 53361 ≤ a * a := by
        have hsquare := Nat.mul_self_le_mul_self ha
        simpa using hsquare
      omega
    omega
  · intro h
    rcases h with rfl | rfl <;> decide

/--
The two decimal candidate intervals from the midpoint calculation contain no
width-matching palindrome.  The first interval contains no square.  The
second contains only 229 and 230, whose padded reversals are different.
-/
theorem decimal_midpoint_palindrome_exclusion {a : Nat} :
    (PaddedPalindrome 10 2 a ∧ 5200 ≤ a^2 ∧ a^2 < 5300) ∨
      (PaddedPalindrome 10 3 a ∧ 52000 ≤ a^2 ∧ a^2 < 53000) → False := by
  intro h
  rcases h with h | h
  · exact decimal_two_square_window_empty h.2
  · have ha : a = 229 ∨ a = 230 :=
      decimal_three_square_window_iff.mp ⟨h.2.1, h.2.2⟩
    rcases ha with rfl | rfl
    · have hne : reverseFixed 10 3 229 ≠ 229 := by decide
      exact hne h.1
    · have hne : reverseFixed 10 3 230 ≠ 230 := by decide
      exact hne h.1

end ReversalMidpointSquares
