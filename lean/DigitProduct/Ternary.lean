import DigitProduct.Cells

/-!
# Ternary products

The ternary part is finite and combinatorial.  A product is a power of two,
and after its word has been fixed the remaining positions only record which
positions contain a ternary digit two.  The module keeps the word enumerators
explicit so that the resulting identities have executable checks as well as
theorems.
-/

namespace DigitProduct

open Paper12

/-- Number of occurrences of the digit two in a word. -/
def countTwos : List Nat → Nat
  | [] => 0
  | d :: ds => (if d = 2 then 1 else 0) + countTwos ds

theorem countTwos_cons_one (ds : List Nat) : countTwos (1 :: ds) = countTwos ds := by
  simp [countTwos]

theorem countTwos_cons_two (ds : List Nat) : countTwos (2 :: ds) = countTwos ds + 1 := by
  simp [countTwos, Nat.add_comm]

theorem ordinaryProduct_eq_two_pow_countTwos {ds : List Nat}
    (hvalid : Valid 3 ds) (hzero : ∀ d ∈ ds, 0 < d) :
    ordinaryProduct ds = 2 ^ countTwos ds := by
  induction ds with
  | nil => simp [ordinaryProduct, countTwos]
  | cons d ds ih =>
    have hd : d < 3 := hvalid d (by simp)
    have hds : Valid 3 ds := by
      intro a ha
      exact hvalid a (by simp [ha])
    have hdpos : 0 < d := hzero d (by simp)
    have hdspos : ∀ a ∈ ds, 0 < a := by
      intro a ha
      exact hzero a (by simp [ha])
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl
    · simp [ordinaryProduct, countTwos, ih hds hdspos]
    · rw [ordinaryProduct, countTwos, if_pos rfl, ih hds hdspos]
      rw [Nat.add_comm 1 (countTwos ds), Nat.pow_succ]
      ac_rfl

theorem nonzeroProduct_eq_two_pow_countTwos {ds : List Nat}
    (hvalid : Valid 3 ds) :
    nonzeroProduct ds = 2 ^ countTwos ds := by
  induction ds with
  | nil => simp [nonzeroProduct, countTwos]
  | cons d ds ih =>
    have hd : d < 3 := hvalid d (by simp)
    have hds : Valid 3 ds := by
      intro a ha
      exact hvalid a (by simp [ha])
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · simp [nonzeroProduct, countTwos, ih hds]
    · simp [nonzeroProduct, countTwos, ih hds]
    · rw [nonzeroProduct, countTwos, if_pos rfl, ih hds]
      rw [Nat.add_comm 1 (countTwos ds), Nat.pow_succ]
      ac_rfl

def ternaryPowerWord (s : Nat) : List Nat := digitsBase 3 (2^s)

def ternaryPowerLength (s : Nat) : Nat := (ternaryPowerWord s).length

def ternaryPowerTwos (s : Nat) : Nat := countTwos (ternaryPowerWord s)

/-- The ordinary ternary power condition, namely the absence of a zero. -/
def zerolessPower (s : Nat) : Prop :=
  ZeroFree 3 (ternaryPowerWord s)

theorem ternaryPowerWord_valid (s : Nat) :
    Valid 3 (ternaryPowerWord s) := by
  exact digits_valid (by decide) _

/-- A Boolean version of the zeroless-power test, used by executable finite
checks. -/
def zerolessPowerB (s : Nat) : Bool :=
  (ternaryPowerWord s).all (fun d => decide (0 < d))

theorem zerolessPowerB_iff (s : Nat) :
    zerolessPowerB s = true ↔ zerolessPower s := by
  simp only [zerolessPowerB, List.all_eq_true]
  constructor
  · intro h
    refine ⟨ternaryPowerWord_valid s, ?_⟩
    intro d hd
    exact of_decide_eq_true (h d hd)
  · rintro ⟨hv, hz⟩ d hd
    exact decide_eq_true_eq.mpr (hz d hd)

instance zerolessPower_decidable (s : Nat) : Decidable (zerolessPower s) :=
  decidable_of_iff (zerolessPowerB s = true) (zerolessPowerB_iff s)

theorem ternaryPower_product_nonzero (s : Nat) :
    nonzeroProduct (ternaryPowerWord s) = 2 ^ ternaryPowerTwos s := by
  exact nonzeroProduct_eq_two_pow_countTwos (ternaryPowerWord_valid s)

theorem ternaryPower_product_ordinary {s : Nat} (h : zerolessPower s) :
    ordinaryProduct (ternaryPowerWord s) = 2 ^ ternaryPowerTwos s := by
  exact ordinaryProduct_eq_two_pow_countTwos h.1 h.2

/-- Binomial coefficients, included because this project uses only Lean's
standard library. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomial n k + binomial n (k + 1)

theorem binomial_zero_right (n : Nat) : binomial n 0 = 1 := by
  cases n <;> rfl

theorem binomial_zero_left (k : Nat) : binomial 0 (k + 1) = 0 := by
  rfl

theorem binomial_succ_succ (n k : Nat) :
    binomial (n + 1) (k + 1) = binomial n k + binomial n (k + 1) := by
  rfl

theorem binomial_eq_zero_of_lt {n k : Nat} (h : n < k) : binomial n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [binomial_succ_succ]
      have h₁ : n < k := by omega
      have h₂ : n < k + 1 := by omega
      rw [ih h₁, ih h₂]

theorem binomial_self (n : Nat) : binomial n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binomial_succ_succ]
    simp [ih, binomial_eq_zero_of_lt (by omega : n < n + 1)]

/-- All binary suffix words with the indicated number of two digits. -/
def binarySuffixWords : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 => (binarySuffixWords r).flatMap (fun w => [1 :: w, 2 :: w])

/-- All ternary suffix words, with zero and one as the two neutral choices. -/
def ternarySuffixWords : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 => (ternarySuffixWords r).flatMap (fun w => [0 :: w, 1 :: w, 2 :: w])

def exactlyTwos (k : Nat) (w : List Nat) : Bool := decide (countTwos w = k)

private theorem sum_indicator {α : Type} (p : α → Bool) (xs : List α) :
    (xs.map (fun x => if p x then 1 else 0)).sum = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.sum_cons, List.countP_cons, ih]
    ac_rfl

private theorem sum_map_add {α : Type} (p q : α → Nat) (xs : List α) :
    (xs.map (fun x => p x + q x)).sum =
      (xs.map p).sum + (xs.map q).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.sum_cons, ih]
    ac_rfl

private theorem sum_map_mul {α : Type} (c : Nat) (p : α → Nat) (xs : List α) :
    (xs.map (fun x => c * p x)).sum = c * (xs.map p).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.sum_cons, ih, Nat.mul_add]

private theorem binary_pair_zero (w : List Nat) :
    List.countP (exactlyTwos 0) [1 :: w, 2 :: w] =
      (if exactlyTwos 0 w then 1 else 0) := by
  by_cases h : countTwos w = 0 <;>
    simp [List.countP_cons, List.countP_nil, exactlyTwos, countTwos, h] <;> omega

private theorem binary_pair_succ (w : List Nat) (k : Nat) :
    List.countP (exactlyTwos (k + 1)) [1 :: w, 2 :: w] =
      (if exactlyTwos (k + 1) w then 1 else 0) +
        (if exactlyTwos k w then 1 else 0) := by
  by_cases h₁ : countTwos w = k
  · by_cases h₂ : countTwos w = k + 1
    · omega
    · simp [List.countP_cons, List.countP_nil, exactlyTwos, countTwos, h₁, h₂] <;> omega
  · by_cases h₂ : countTwos w = k + 1
    · simp [List.countP_cons, List.countP_nil, exactlyTwos, countTwos, h₁, h₂] <;> omega
    · simp [List.countP_cons, List.countP_nil, exactlyTwos, countTwos, h₁, h₂] <;> omega

private theorem binary_sum_zero (xs : List (List Nat)) :
    (xs.map (fun w => List.countP (exactlyTwos 0) [1 :: w, 2 :: w])).sum =
      List.countP (exactlyTwos 0) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map, List.sum_cons, binary_pair_zero, ih]
    simpa [List.countP_cons, Nat.add_comm] using sum_indicator (exactlyTwos 0) (w :: ws)

private theorem binary_sum_succ (xs : List (List Nat)) (k : Nat) :
    (xs.map (fun w => List.countP (exactlyTwos (k + 1)) [1 :: w, 2 :: w])).sum =
      List.countP (exactlyTwos (k + 1)) xs +
        List.countP (exactlyTwos k) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map, List.sum_cons, binary_pair_succ, ih]
    rw [sum_map_add]
    rw [sum_indicator, sum_indicator]
    simp [List.countP_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem binary_count_step_zero (r : Nat) :
    List.countP (exactlyTwos 0) (binarySuffixWords (r + 1)) =
      List.countP (exactlyTwos 0) (binarySuffixWords r) := by
  rw [show binarySuffixWords (r + 1) =
      (binarySuffixWords r).flatMap (fun w => [1 :: w, 2 :: w]) by rfl]
  rw [List.countP_flatMap]
  simpa [Function.comp_def] using binary_sum_zero (binarySuffixWords r)

private theorem binary_count_step_succ (r k : Nat) :
    List.countP (exactlyTwos (k + 1)) (binarySuffixWords (r + 1)) =
      List.countP (exactlyTwos (k + 1)) (binarySuffixWords r) +
        List.countP (exactlyTwos k) (binarySuffixWords r) := by
  rw [show binarySuffixWords (r + 1) =
      (binarySuffixWords r).flatMap (fun w => [1 :: w, 2 :: w]) by rfl]
  rw [List.countP_flatMap]
  simpa [Function.comp_def] using binary_sum_succ (binarySuffixWords r) k

theorem binary_suffix_count (r k : Nat) :
    List.countP (exactlyTwos k) (binarySuffixWords r) = binomial r k := by
  induction r generalizing k with
  | zero =>
    cases k <;> simp [binarySuffixWords, exactlyTwos, countTwos, binomial]
  | succ r ih =>
    cases k with
    | zero =>
      rw [binary_count_step_zero, ih]
      simp [binomial]
    | succ k =>
      rw [binary_count_step_succ, ih, ih]
      simpa [Nat.add_comm] using (binomial_succ_succ r k).symm

private theorem ternary_pair_zero (w : List Nat) :
    List.countP (exactlyTwos 0) [0 :: w, 1 :: w, 2 :: w] =
      2 * (if exactlyTwos 0 w then 1 else 0) := by
  by_cases h : countTwos w = 0 <;>
    simp [List.countP_cons, List.countP_nil, exactlyTwos, countTwos, h]

private theorem ternary_pair_succ (w : List Nat) (k : Nat) :
    List.countP (exactlyTwos (k + 1)) [0 :: w, 1 :: w, 2 :: w] =
      2 * (if exactlyTwos (k + 1) w then 1 else 0) +
        (if exactlyTwos k w then 1 else 0) := by
  by_cases h₁ : countTwos w = k
  · by_cases h₂ : countTwos w = k + 1
    · omega
    · simp [List.countP_cons, List.countP_nil, exactlyTwos, countTwos, h₁, h₂] <;> omega
  · by_cases h₂ : countTwos w = k + 1
    · simp [List.countP_cons, List.countP_nil, exactlyTwos, countTwos, h₁, h₂] <;> omega
    · simp [List.countP_cons, List.countP_nil, exactlyTwos, countTwos, h₁, h₂] <;> omega

private theorem ternary_sum_zero (xs : List (List Nat)) :
    (xs.map (fun w => List.countP (exactlyTwos 0) [0 :: w, 1 :: w, 2 :: w])).sum =
      2 * List.countP (exactlyTwos 0) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map, List.sum_cons, ternary_pair_zero, ih]
    rw [sum_map_mul, sum_indicator]
    simp only [List.countP_cons]
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    ac_rfl

private theorem ternary_sum_succ (xs : List (List Nat)) (k : Nat) :
    (xs.map (fun w => List.countP (exactlyTwos (k + 1)) [0 :: w, 1 :: w, 2 :: w])).sum =
      2 * List.countP (exactlyTwos (k + 1)) xs +
        List.countP (exactlyTwos k) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map, List.sum_cons, ternary_pair_succ, ih]
    rw [sum_map_add]
    -- The first summand has a constant factor two.
    rw [sum_map_mul, sum_indicator, sum_indicator]
    simp only [List.countP_cons]
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    ac_rfl

private theorem ternary_count_step_zero (r : Nat) :
    List.countP (exactlyTwos 0) (ternarySuffixWords (r + 1)) =
      2 * List.countP (exactlyTwos 0) (ternarySuffixWords r) := by
  rw [show ternarySuffixWords (r + 1) =
      (ternarySuffixWords r).flatMap (fun w => [0 :: w, 1 :: w, 2 :: w]) by rfl]
  rw [List.countP_flatMap]
  simpa [Function.comp_def] using ternary_sum_zero (ternarySuffixWords r)

private theorem ternary_count_step_succ (r k : Nat) :
    List.countP (exactlyTwos (k + 1)) (ternarySuffixWords (r + 1)) =
      2 * List.countP (exactlyTwos (k + 1)) (ternarySuffixWords r) +
        List.countP (exactlyTwos k) (ternarySuffixWords r) := by
  rw [show ternarySuffixWords (r + 1) =
      (ternarySuffixWords r).flatMap (fun w => [0 :: w, 1 :: w, 2 :: w]) by rfl]
  rw [List.countP_flatMap]
  simpa [Function.comp_def] using ternary_sum_succ (ternarySuffixWords r) k

theorem countTwos_le_length (w : List Nat) : countTwos w ≤ w.length := by
  induction w with
  | nil => simp [countTwos]
  | cons d ds ih =>
    by_cases h : d = 2 <;> simp [countTwos, h, ih] <;> omega

theorem ternarySuffixWords_mem_length {r : Nat} {w : List Nat}
    (hw : w ∈ ternarySuffixWords r) : w.length = r := by
  induction r generalizing w with
  | zero => simpa [ternarySuffixWords] using hw
  | succ r ih =>
    rw [ternarySuffixWords] at hw
    obtain ⟨v, hv, hw⟩ := List.mem_flatMap.mp hw
    have hvlen := ih hv
    simp at hw
    rcases hw with rfl | rfl | rfl <;> simp [hvlen]

theorem binarySuffixWords_mem_length {r : Nat} {w : List Nat}
    (hw : w ∈ binarySuffixWords r) : w.length = r := by
  induction r generalizing w with
  | zero => simpa [binarySuffixWords] using hw
  | succ r ih =>
    rw [binarySuffixWords] at hw
    obtain ⟨v, hv, hw⟩ := List.mem_flatMap.mp hw
    have hvlen := ih hv
    simp at hw
    rcases hw with rfl | rfl <;> simp [hvlen]

private theorem ternary_count_zero_above {r k : Nat} (h : r < k) :
    List.countP (exactlyTwos k) (ternarySuffixWords r) = 0 := by
  apply (List.countP_eq_zero).2
  intro w hw hp
  have heq : countTwos w = k := of_decide_eq_true hp
  have hlen := ternarySuffixWords_mem_length hw
  have hcount := countTwos_le_length w
  omega

theorem ternary_suffix_count {r k : Nat} (hk : k ≤ r) :
    List.countP (exactlyTwos k) (ternarySuffixWords r) =
      binomial r k * 2 ^ (r - k) := by
  induction r generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [ternarySuffixWords, exactlyTwos, countTwos, binomial]
  | succ r ih =>
    cases k with
    | zero =>
      rw [ternary_count_step_zero, ih (by omega)]
      simp [binomial, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    | succ k =>
      have hk' : k ≤ r := by omega
      by_cases hkr : k + 1 ≤ r
      · rw [ternary_count_step_succ, ih hkr, ih hk']
        rw [binomial_succ_succ]
        have hsub : r - (k + 1) + 1 = r - k := by
          calc
            r - (k + 1) + 1 = r + 1 - (k + 1) :=
              (Nat.sub_add_comm hkr).symm
            _ = r - k := Nat.succ_sub_succ_eq_sub r k
        rw [Nat.succ_sub_succ_eq_sub, ← hsub, Nat.pow_succ]
        simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        ac_rfl
      · have hk_eq : k = r := by omega
        subst k
        rw [ternary_count_step_succ, ternary_count_zero_above (by omega), ih (by omega)]
        simp [binomial_self]

theorem ordinaryProduct_append (xs ys : List Nat) :
    ordinaryProduct (xs ++ ys) = ordinaryProduct xs * ordinaryProduct ys := by
  induction xs with
  | nil => simp [ordinaryProduct]
  | cons d xs ih =>
    simp only [List.cons_append, ordinaryProduct, ih, Nat.mul_assoc]

theorem nonzeroProduct_append (xs ys : List Nat) :
    nonzeroProduct (xs ++ ys) = nonzeroProduct xs * nonzeroProduct ys := by
  induction xs with
  | nil => simp [nonzeroProduct]
  | cons d xs ih =>
    simp only [List.cons_append, nonzeroProduct, ih, Nat.mul_assoc]

theorem countTwos_append (xs ys : List Nat) :
    countTwos (xs ++ ys) = countTwos xs + countTwos ys := by
  induction xs with
  | nil => simp [countTwos]
  | cons d xs ih =>
    simp only [List.cons_append, countTwos, ih, Nat.add_assoc]

theorem binarySuffixWords_mem_valid {r : Nat} {w : List Nat}
    (hw : w ∈ binarySuffixWords r) : Valid 3 w := by
  induction r generalizing w with
  | zero =>
    simp [binarySuffixWords] at hw
    subst w
    simp [Valid]
  | succ r ih =>
    rw [binarySuffixWords] at hw
    obtain ⟨v, hv, hw⟩ := List.mem_flatMap.mp hw
    have hvvalid := ih hv
    have hw' : w ∈ [1 :: v, 2 :: v] := hw
    simp at hw'
    rcases hw' with rfl | rfl
    · intro d hd
      simp at hd
      rcases hd with rfl | hd
      · decide
      · exact hvvalid d hd
    · intro d hd
      simp at hd
      rcases hd with rfl | hd
      · decide
      · exact hvvalid d hd

theorem ternarySuffixWords_mem_valid {r : Nat} {w : List Nat}
    (hw : w ∈ ternarySuffixWords r) : Valid 3 w := by
  induction r generalizing w with
  | zero =>
    simp [ternarySuffixWords] at hw
    subst w
    simp [Valid]
  | succ r ih =>
    rw [ternarySuffixWords] at hw
    obtain ⟨v, hv, hw⟩ := List.mem_flatMap.mp hw
    have hvvalid := ih hv
    have hw' : w ∈ [0 :: v, 1 :: v, 2 :: v] := hw
    simp at hw'
    rcases hw' with rfl | rfl | rfl
    all_goals
      intro d hd
      simp at hd
      rcases hd with rfl | hd
      · decide
      · exact hvvalid d hd

def ordinaryCompletionWords (L s : Nat) : List (List Nat) :=
  if _hs : zerolessPower s then
    if _ht : ternaryPowerLength s ≤ L then
      (binarySuffixWords (L - ternaryPowerLength s)).filter
        (exactlyTwos (s - ternaryPowerTwos s)) |>.map
        (fun suffix => ternaryPowerWord s ++ suffix)
    else []
  else []

def nonzeroCompletionWords (L s : Nat) : List (List Nat) :=
  if _ht : ternaryPowerLength s ≤ L then
    (ternarySuffixWords (L - ternaryPowerLength s)).filter
      (exactlyTwos (s - ternaryPowerTwos s)) |>.map
      (fun suffix => ternaryPowerWord s ++ suffix)
  else []

def ordinaryCompletionCount (L s : Nat) : Nat :=
  (ordinaryCompletionWords L s).length

def nonzeroCompletionCount (L s : Nat) : Nat :=
  (nonzeroCompletionWords L s).length

theorem ordinary_completion_count_formula {L s : Nat}
    (hs : zerolessPower s) (ht : ternaryPowerLength s ≤ L) :
    ordinaryCompletionCount L s =
      binomial (L - ternaryPowerLength s) (s - ternaryPowerTwos s) := by
  classical
  simp only [ordinaryCompletionCount, ordinaryCompletionWords]
  rw [dif_pos hs, dif_pos ht]
  simp only [List.length_map]
  rw [← List.countP_eq_length_filter]
  exact binary_suffix_count _ _

theorem nonzero_completion_count_formula {L s : Nat} (ht : ternaryPowerLength s ≤ L) :
    nonzeroCompletionCount L s =
      if s - ternaryPowerTwos s ≤ L - ternaryPowerLength s then
        binomial (L - ternaryPowerLength s) (s - ternaryPowerTwos s) *
          2 ^ (L - ternaryPowerLength s - (s - ternaryPowerTwos s))
      else 0 := by
  classical
  simp only [nonzeroCompletionCount, nonzeroCompletionWords]
  rw [dif_pos ht]
  simp only [List.length_map]
  by_cases hr : s - ternaryPowerTwos s ≤ L - ternaryPowerLength s
  · rw [if_pos hr]
    rw [← List.countP_eq_length_filter]
    exact ternary_suffix_count hr
  · rw [if_neg hr]
    rw [← List.countP_eq_length_filter]
    exact ternary_count_zero_above (Nat.lt_of_not_ge hr)

def ordinaryTernaryCount (L : Nat) : Nat :=
  ((List.range (L + 1)).map (fun s => ordinaryCompletionCount L s)).sum

def nonzeroTernaryCount (L : Nat) : Nat :=
  ((List.range (L + 1)).map (fun s => nonzeroCompletionCount L s)).sum

def ordinaryFormulaTerm (L s : Nat) : Nat :=
  if _hs : zerolessPower s then
    if _ht : ternaryPowerLength s ≤ L then
      binomial (L - ternaryPowerLength s) (s - ternaryPowerTwos s)
    else 0
  else 0

def nonzeroFormulaTerm (L s : Nat) : Nat :=
  if _ht : ternaryPowerLength s ≤ L then
    if _hr : s - ternaryPowerTwos s ≤ L - ternaryPowerLength s then
      binomial (L - ternaryPowerLength s) (s - ternaryPowerTwos s) *
        2 ^ (L - ternaryPowerLength s - (s - ternaryPowerTwos s))
    else 0
  else 0

theorem ordinary_completion_formula_term (L s : Nat) :
    ordinaryCompletionCount L s = ordinaryFormulaTerm L s := by
  classical
  by_cases hs : zerolessPower s
  · by_cases ht : ternaryPowerLength s ≤ L
    · rw [ordinary_completion_count_formula hs ht]
      simp [ordinaryFormulaTerm, hs, ht]
    · simp [ordinaryCompletionCount, ordinaryCompletionWords, ordinaryFormulaTerm, hs, ht]
  · simp [ordinaryCompletionCount, ordinaryCompletionWords, ordinaryFormulaTerm, hs]

theorem nonzero_completion_formula_term (L s : Nat) :
    nonzeroCompletionCount L s = nonzeroFormulaTerm L s := by
  classical
  by_cases ht : ternaryPowerLength s ≤ L
  · rw [nonzero_completion_count_formula ht]
    simp [nonzeroFormulaTerm, ht]
  · simp [nonzeroCompletionCount, nonzeroCompletionWords, nonzeroFormulaTerm, ht]

theorem ordinary_ternary_count_formula (L : Nat) :
    ordinaryTernaryCount L =
      ((List.range (L + 1)).map (fun s => ordinaryFormulaTerm L s)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  exact ordinary_completion_formula_term L s

theorem nonzero_ternary_count_formula (L : Nat) :
    nonzeroTernaryCount L =
      ((List.range (L + 1)).map (fun s => nonzeroFormulaTerm L s)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  exact nonzero_completion_formula_term L s

def zerolessExponentsUpTo (N : Nat) : List Nat :=
  (List.range (N + 1)).filter zerolessPowerB

end DigitProduct
