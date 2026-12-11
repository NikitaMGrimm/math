import Std

namespace ReversalMidpointSquares

/-!
The definitions in this file use integer arithmetic for fixed-width radix
words.  In particular, a prefix cell is half-open at its upper endpoint.

The last theorem formalizes the finite decimal obstruction that remains after
the asymptotic midpoint reduction in `notes/reversal-midpoint-squares.md`.
It does not formalize that reduction or make a claim about all of A059795.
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
