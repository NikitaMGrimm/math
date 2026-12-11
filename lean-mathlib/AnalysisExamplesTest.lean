import AnalysisExamples

namespace PrefixWordsMathlib

example :
    (5 : ℝ) * 10 ^ 2 ≤ 529 ∧ (529 : ℝ) < (5 + 1) * 10 ^ 2 := by
  norm_num

example :
    Real.log (5 : ℝ) + ((2 : ℕ) : ℝ) * Real.log 10 ≤ Real.log 529 ∧
      Real.log 529 < Real.log ((5 : ℝ) + 1) + ((2 : ℕ) : ℝ) * Real.log 10 := by
  exact (real_prefix_cell_iff_log (a := 5) (b := 10) (x := 529) (k := 2)
    (by norm_num) (by norm_num) (by norm_num)).mp (by norm_num)

example :
    (5 : ℝ) * 10 ^ 2 ≤ 500 ∧ (500 : ℝ) < (5 + 1) * 10 ^ 2 := by
  apply (real_prefix_cell_iff_log (a := 5) (b := 10) (x := 500) (k := 2)
    (by norm_num) (by norm_num) (by norm_num)).mpr
  exact (real_prefix_cell_iff_log (a := 5) (b := 10) (x := 500) (k := 2)
    (by norm_num) (by norm_num) (by norm_num)).mp (by norm_num)

example :
    ¬ (Real.log (5 : ℝ) + ((2 : ℕ) : ℝ) * Real.log 10 ≤ Real.log 600 ∧
      Real.log 600 < Real.log ((5 : ℝ) + 1) + ((2 : ℕ) : ℝ) * Real.log 10) := by
  intro hlog
  have hcell := (real_prefix_cell_iff_log (a := 5) (b := 10) (x := 600) (k := 2)
    (by norm_num) (by norm_num) (by norm_num)).mpr hlog
  norm_num at hcell

end PrefixWordsMathlib
