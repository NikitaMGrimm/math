import Paper12
import CrossBase
import SelfPrefixSevenBases
import FermatPrefix
import PrimePrefix
import PrimeRadical
import ReversalMidpointSquares
import ReciprocalDefects
import DigitProductCheck
import BernoulliPrefixes
import Paper9Check
import RothPowerSums
import Paper14
import Paper5
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/- Fail the build if any public Paper12 theorem has a dependency outside the whitelist. -/
run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound,
    ``Lean.ofReduceBool]
  let env ← Lean.getEnv
  let roots : List Lean.Name := [`Paper12, `CrossBase, `SelfPrefixSevenBases,
    `FermatPrefix, `PrimePrefix, `PrimeRadical,
    `ReversalMidpointSquares, `ReciprocalDefects, `DigitProduct,
    `BernoulliPrefixes, `Paper9, `RothPowerSums, `Paper14, `Paper5]
  for (n, _) in env.constants.toList do
    if roots.any (fun root => root.isPrefixOf n) && Lean.wasOriginallyTheorem env n then
      for dep in (← Lean.collectAxioms n) do
        unless allowed.contains dep do
          throwError "{n} depends on {dep}"

#print axioms Paper12.missing_criterion
#print axioms Paper12.missing_succ_iff
#print axioms Paper12.one_matches
#print axioms Paper12.one_not_missing
#print axioms Paper12.count_eq_rotation
#print axioms Paper12.density_decimal_bounds
#print axioms Paper12.density_lower
#print axioms Paper12.density_upper
#print axioms Paper12.cons_bounds
#print axioms Paper12.digits_head
#print axioms Paper12.digits_of_word
#print axioms Paper12.digits_prefix_div
#print axioms Paper12.digits_prefix_iff
#print axioms Paper12.prefix_cell_unique
#print axioms Paper12.digits_prefix_cell_exists_unique
#print axioms Paper12.floorDiv_eq_iff
#print axioms Paper12.prefix_cell_remainder_iff
#print axioms Paper12.digits_prefix_remainder_iff
#print axioms Paper12.digits_prefix_floor_iff
#print axioms Paper12.prefix_floor_cell_unique
#print axioms Paper12.digits_prefix_floor_cell_exists_unique
#print axioms Paper12.digits_spec
#print axioms Paper12.digits_ten_binary
#print axioms Paper12.digits_ten_decimal
#print axioms Paper12.digits_valid
#print axioms Paper12.digits_value
#print axioms Paper12.exponent_unique
#print axioms Paper12.value_append
#print axioms Paper12.value_injective
#print axioms Paper12.value_lt
#print axioms Paper12.certified_log
#print axioms Paper12.difference_eq
#print axioms Paper12.enum_first
#print axioms Paper12.enum_ge_index
#print axioms Paper12.enum_mem
#print axioms Paper12.enum_return
#print axioms Paper12.enum_step
#print axioms Paper12.enum_strict
#print axioms Paper12.enum_surjective
#print axioms Paper12.enum_unique
#print axioms Paper12.first_four
#print axioms Paper12.next_exists
#print axioms Paper12.next_of_first
#print axioms Paper12.three_gaps
#print axioms Paper12.missing_separation
#print axioms Paper12.missing_lengths_separated
#print axioms Paper12.infinitely_nineteen
#print axioms Paper12.infinitely_sixteen
#print axioms Paper12.infinitely_three
#print axioms Paper12.before_97
#print axioms Paper12.difference_97
#print axioms Paper12.first_difference
#print axioms Paper12.initial_lengths
#print axioms Paper12.zero_conventions
#print axioms Paper12.not_eventually_periodic
#print axioms Paper12.first_return
#print axioms Paper12.first_return_partition
#print axioms Paper12.gapAt_cases
#print axioms Paper12.Rotation.above_implies
#print axioms Paper12.Rotation.carry_balance
#print axioms Paper12.Rotation.eventually_comparisons
#print axioms Paper12.Rotation.eventually_gt
#print axioms Paper12.Rotation.eventually_lt
#print axioms Paper12.Rotation.eventually_tail_gt
#print axioms Paper12.Rotation.eventually_tail_lt
#print axioms Paper12.Rotation.exists_mantissa_between
#print axioms Paper12.Rotation.growth
#print axioms Paper12.Rotation.missing_iff
#print axioms Paper12.Rotation.power_lt_two_scale
#print axioms Paper12.Rotation.power_ne_two_pow
#print axioms Paper12.Rotation.scale_le_power
#print axioms Paper12.Rotation.tailCount_mono
#print axioms Paper12.Rotation.tally_le
#print axioms Paper12.Rotation.tally_mono
#print axioms CrossBase.prefix_cell_iff
#print axioms CrossBase.rational_hit_in_interval_iff_endpoints
#print axioms CrossBase.finite_input_cell_floor_hit_iff_endpoints
#print axioms SelfPrefixSevenBases.binomial_succ_succ
#print axioms SelfPrefixSevenBases.binomial_pos_of_le
#print axioms SelfPrefixSevenBases.binomial_eq_zero_of_lt
#print axioms SelfPrefixSevenBases.binomial_succ_one
#print axioms SelfPrefixSevenBases.centralBinomial_pos
#print axioms SelfPrefixSevenBases.shiftedBinomial_pos
#print axioms SelfPrefixSevenBases.central_prefix_iff_cell
#print axioms SelfPrefixSevenBases.shifted_prefix_iff_cell
#print axioms SelfPrefixSevenBases.central_prefix_iff_quotient
#print axioms SelfPrefixSevenBases.shifted_prefix_iff_quotient
#print axioms SelfPrefixSevenBases.paper_radices_nodup
#print axioms SelfPrefixSevenBases.paper_radices_mem
#print axioms SelfPrefixSevenBases.central_binomial_four
#print axioms SelfPrefixSevenBases.central_binomial_seventeen
#print axioms SelfPrefixSevenBases.central_binary_certificate
#print axioms SelfPrefixSevenBases.central_binary_seventeen_certificate
#print axioms FermatPrefix.fermatPrefixHit_iff_prefix
#print axioms FermatPrefix.dyadic_candidate_mem_block
#print axioms FermatPrefix.candidate_cell_of_normalized
#print axioms FermatPrefix.dyadic_block_hit_iff_of_candidate_cells
#print axioms FermatPrefix.dyadic_block_hit_iff_of_normalized
#print axioms PrimePrefix.primePrefix_iff_append
#print axioms PrimePrefix.primePrefix_iff_quotient_remainder
#print axioms PrimePrefix.suffix_length_unique
#print axioms PrimePrefix.append_compose
#print axioms PrimePrefix.primePrefix_trans
#print axioms PrimeRadical.mem_primeFactors_iff
#print axioms PrimeRadical.mem_primeFactors_iff_of_pos
#print axioms PrimeRadical.primeFactors_nodup
#print axioms PrimeRadical.radical_pos
#print axioms PrimeRadical.squarefree_iff_support
#print axioms PrimeRadical.squarefree_iff_prime_square_not_dvd_of_pos
#print axioms PrimeRadical.radicalStrictPrefix_iff_cell
#print axioms PrimeRadical.radicalStrictPrefix_iff_append
#print axioms ReversalMidpointSquares.square_reversal_prefix_cell_iff
#print axioms ReversalMidpointSquares.decimal_two_square_window_empty
#print axioms ReversalMidpointSquares.decimal_three_square_window_iff
#print axioms ReversalMidpointSquares.decimal_midpoint_palindrome_exclusion
#print axioms ReciprocalDefects.defectAt_iff_pronic_power
#print axioms ReciprocalDefects.defectAt_pronic_base
#print axioms ReciprocalDefects.defectAt_one_iff_pronic
#print axioms ReciprocalDefects.not_defectAt_zero
#print axioms DigitProduct.decimal_product_prefix_iff
#print axioms DigitProduct.binary_nonzero_product_cell
#print axioms DigitProduct.ordinary_completion_count_formula
#print axioms DigitProduct.nonzero_completion_count_formula
#print axioms DigitProduct.zeroless_exponents_up_to_5000
#print axioms DigitProduct.known_ordinary_contribution_formula
#print axioms BernoulliPrefixes.phase_hit_iff_prefix
#print axioms BernoulliPrefixes.phase_cell_exponent_unique
#print axioms BernoulliPrefixes.mem_vonStaudtSupport_iff_of_pos
#print axioms BernoulliPrefixes.six_dvd_vonStaudtDenominator
#print axioms BernoulliPrefixes.truncatedDenominator_period
#print axioms BernoulliPrefixes.truncatedVonStaudt_period
#print axioms Paper9.factorialSeq_succ
#print axioms Paper9.partitionsAtMost_recurrence
#print axioms Paper9.digits_prefix_iff_integerPrefixCell
#print axioms Paper9.digits_prefix_iff_floorPrefixCell
#print axioms Paper9.floorDiv_eq_iff_integerCell
#print axioms Paper9.factorialPrefixHit_iff_digits
#print axioms RothPowerSums.powerSum_succ
#print axioms RothPowerSums.powerSum_recurrence
#print axioms RothPowerSums.intPowerSum_recurrence
#print axioms RothPowerSums.binomial_square_expansion
#print axioms RothPowerSums.binomial_cube_expansion
#print axioms RothPowerSums.geometricSum_succ
#print axioms RothPowerSums.power_sub_one_eq
#print axioms RothPowerSums.geometricSum_strict_mono
#print axioms RothPowerSums.shifted_power_cross_lt
#print axioms Paper14.factorial_add_eq_mul_tail
#print axioms Paper14.pascal_recurrence
#print axioms Paper14.binomial_eq_zero_of_lt
#print axioms Paper14.binomial_self
#print axioms Paper14.binomial_one
#print axioms Paper14.binomial_symm
#print axioms Paper14.binomialPrefixCell_symm
#print axioms Paper5.Matrix2.det_mul
#print axioms Paper5.Matrix2.trace_mul_comm
#print axioms Paper5.Matrix2.det_pow
#print axioms Paper5.Matrix2.cayley_hamilton
#print axioms Paper5.Matrix2.power_recurrence
#print axioms Paper5.Matrix2.act_mul
#print axioms Paper5.Matrix2.orbit_eq_power
#print axioms Paper5.cat_entry_recurrence
#print axioms Paper5.catOrbit_x_recurrence
#print axioms Paper5.catOrbit_y_recurrence
