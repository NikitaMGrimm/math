import FermatPrefix

namespace FermatPrefix

open Paper12

example : fermat 1 = 5 := by decide

example : fermat 2 = 17 := by decide

example : indexBlock 2 5 := by simp [indexBlock]

example : dyadicCandidate 3 1 2 = 6 := by decide

example : candidateCell 0 3 1 2 4 := by
  exact candidate_cell_of_normalized (by decide) (by decide) (by decide)

example : fermatPrefixHit 0 1 0 2 := by
  have hblock := dyadic_block_hit_iff_of_normalized
    (j := 0) (p := 1) (q := 0) (L := 1)
    (by decide) (by decide) (by decide)
  exact (hblock 2 (by simp [indexBlock])).mpr rfl

example {n : Nat} (hn : indexBlock 2 n) :
    fermatPrefixHit 0 3 1 n ↔ n = 6 := by
  have hblock := dyadic_block_hit_iff_of_normalized
    (j := 0) (p := 3) (q := 1) (L := 2)
    (by decide) (by decide) (by decide)
  simpa using hblock n hn

example {n : Nat} (hn : indexBlock 3 n) :
    fermatPrefixHit 2 5 2 n ↔ n = 10 := by
  have hblock := dyadic_block_hit_iff_of_normalized
    (j := 2) (p := 5) (q := 2) (L := 3)
    (by decide) (by decide) (by decide)
  simpa using hblock n hn

example :
    fermatPrefixHit 0 3 1 6 ↔
      digitsBase 2 6 <+: digitsBase 2 (fermatNumerator 0 3 6 / 2) := by
  exact fermatPrefixHit_iff_prefix (by decide)

end FermatPrefix
