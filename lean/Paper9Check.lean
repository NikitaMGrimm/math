import Paper9

namespace Paper9

open Paper12

/-! Focused finite checks for the Paper 9 elementary core. -/

example : factorialSeq 0 = 1 := factorialSeq_zero
example : factorialSeq 6 = 720 := by native_decide
example : factorialSeq 7 = 7 * factorialSeq 6 := factorialSeq_succ 6
example : 0 < factorialSeq 217 := factorialSeq_pos 217

example : partitionsAtMost 10 10 = 42 := by native_decide
example : partitionsAtMost 7 3 = 8 := by native_decide
example : partitionNumber 0 = 1 := by native_decide
example :
    (List.range 11).map partitionNumber =
      [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42] := by
  native_decide

example :
    partitionsAtMost 7 3 =
      partitionsAtMost 7 2 + partitionsAtMost (7 - 3) 3 := by
  simpa using partitionsAtMost_recurrence 6 2

example : integerPrefixCell 10 12 1234 2 := by
  change 12 * 10^2 ≤ 1234 ∧ 1234 < (12 + 1) * 10^2
  decide

example : ¬ integerPrefixCell 10 13 1234 2 := by
  change ¬ (13 * 10^2 ≤ 1234 ∧ 1234 < (13 + 1) * 10^2)
  decide

example : floorPrefixCell 10 12 1234 10 1 := by
  change 12 * 10^1 * 10 ≤ 1234 ∧ 1234 < (12 + 1) * 10^1 * 10
  decide

example :
    digitsBase 10 12 <+: digitsBase 10 (floorDiv 1234 10) := by
  exact (digits_prefix_iff_floorPrefixCell (b := 10) (a := 12)
    (p := 1234) (q := 10) (by decide) (by decide) (by decide)).2
    ⟨1, by
      change 12 * 10^1 * 10 ≤ 1234 ∧ 1234 < (12 + 1) * 10^1 * 10
      decide⟩

example : integerPrefixCell 10 1 (factorialSeq 1) 0 := by
  change 1 * 10^0 ≤ factorialSeq 1 ∧ factorialSeq 1 < (1 + 1) * 10^0
  native_decide
example : integerPrefixCell 10 2 (factorialSeq 2) 0 := by
  change 2 * 10^0 ≤ factorialSeq 2 ∧ factorialSeq 2 < (2 + 1) * 10^0
  native_decide
example : integerPrefixCell 10 198 (factorialSeq 198) 368 := by
  change 198 * 10^368 ≤ factorialSeq 198 ∧
    factorialSeq 198 < (198 + 1) * 10^368
  native_decide
example : integerPrefixCell 10 217 (factorialSeq 217) 412 := by
  change 217 * 10^412 ≤ factorialSeq 217 ∧
    factorialSeq 217 < (217 + 1) * 10^412
  native_decide

example : factorialPrefixHit 10 198 := by
  refine ⟨368, ?_⟩
  change 198 * 10^368 ≤ factorialSeq 198 ∧
    factorialSeq 198 < (198 + 1) * 10^368
  native_decide
example : factorialPrefixHit 10 217 := by
  refine ⟨412, ?_⟩
  change 217 * 10^412 ≤ factorialSeq 217 ∧
    factorialSeq 217 < (217 + 1) * 10^412
  native_decide
example :
    digitsBase 10 198 <+: digitsBase 10 (factorialSeq 198) := by
  exact (factorialPrefixHit_iff_digits (b := 10) (n := 198)
    (by decide) (by decide)).mp (by
      refine ⟨368, ?_⟩
      change 198 * 10^368 ≤ factorialSeq 198 ∧
        factorialSeq 198 < (198 + 1) * 10^368
      native_decide)
example :
    digitsBase 10 217 <+: digitsBase 10 (factorialSeq 217) := by
  exact (factorialPrefixHit_iff_digits (b := 10) (n := 217)
    (by decide) (by decide)).mp (by
      refine ⟨412, ?_⟩
      change 217 * 10^412 ≤ factorialSeq 217 ∧
        factorialSeq 217 < (217 + 1) * 10^412
      native_decide)
example : ¬ factorialPrefixHit 10 3 := by
  intro h
  have hp := (factorialPrefixHit_iff_digits (b := 10) (n := 3)
    (by decide) (by decide)).mp h
  exact (by native_decide : ¬ digitsBase 10 3 <+: digitsBase 10 (factorialSeq 3)) hp

#print axioms factorialSeq_succ
#print axioms partitionsAtMost_recurrence
#print axioms digits_prefix_iff_integerPrefixCell
#print axioms digits_prefix_iff_floorPrefixCell
#print axioms floorDiv_eq_iff_integerCell
#print axioms factorialPrefixHit_iff_digits

end Paper9
