import A059795Chunk01
import A059795Chunk02
import A059795Chunk03
import A059795Chunk04
import A059795Chunk05
import A059795Chunk06
import A059795Chunk07
import A059795Chunk08
import A059795Chunk09
import A059795Chunk10
import A059795Chunk11
import A059795Chunk12
import A059795Chunk13
import A059795Chunk14
import A059795Chunk15
import A059795Chunk16

namespace A059795Exhaustive

theorem scanHighUntil_split {lo mid hi : Nat} (hlo : lo ≤ mid) (hmid : mid ≤ hi)
    (hleft : scanHighUntil mid lo = true)
    (hright : scanHighUntil hi (mid + 1) = true) :
    scanHighUntil hi lo = true := by
  generalize hk : mid - lo = k
  induction k generalizing lo with
  | zero =>
    have heq : lo = mid := by omega
    subst lo
    have hleft' := hleft
    rw [scanHighUntil] at hleft'
    rw [if_neg (by omega : ¬ mid < mid)] at hleft'
    have hparts : scanBlock mid = true ∧ scanHighUntil mid (mid + 1) = true :=
      (Bool.and_eq_true (scanBlock mid) (scanHighUntil mid (mid + 1))).mp hleft'
    rw [scanHighUntil]
    rw [if_neg (by omega : ¬ hi < mid)]
    exact Eq.mpr (Bool.and_eq_true (scanBlock mid) (scanHighUntil hi (mid + 1)))
      ⟨hparts.1, hright⟩
  | succ k ih =>
    have hnot : ¬ mid < lo := by omega
    have hleft' := hleft
    rw [scanHighUntil] at hleft'
    rw [if_neg hnot] at hleft'
    have hparts : scanBlock lo = true ∧ scanHighUntil mid (lo + 1) = true :=
      (Bool.and_eq_true (scanBlock lo) (scanHighUntil mid (lo + 1))).mp hleft'
    have hstep : mid - (lo + 1) = k := by omega
    have hrec := ih (lo := lo + 1) (by omega) hparts.2 hstep
    rw [scanHighUntil]
    rw [if_neg (by omega : ¬ hi < lo)]
    exact Eq.mpr (Bool.and_eq_true (scanBlock lo) (scanHighUntil hi (lo + 1)))
      ⟨hparts.1, hrec⟩

theorem scan16_no_candidate : scan16 = true := by
  have h01 : scanHighUntil 15624999 10000000 = true := scan_chunk_01
  have h02 : scanHighUntil 21249999 15625000 = true := scan_chunk_02
  have h03 : scanHighUntil 26874999 21250000 = true := scan_chunk_03
  have h04 : scanHighUntil 32499999 26875000 = true := scan_chunk_04
  have h05 : scanHighUntil 38124999 32500000 = true := scan_chunk_05
  have h06 : scanHighUntil 43749999 38125000 = true := scan_chunk_06
  have h07 : scanHighUntil 49374999 43750000 = true := scan_chunk_07
  have h08 : scanHighUntil 54999999 49375000 = true := scan_chunk_08
  have h09 : scanHighUntil 60624999 55000000 = true := scan_chunk_09
  have h10 : scanHighUntil 66249999 60625000 = true := scan_chunk_10
  have h11 : scanHighUntil 71874999 66250000 = true := scan_chunk_11
  have h12 : scanHighUntil 77499999 71875000 = true := scan_chunk_12
  have h13 : scanHighUntil 83124999 77500000 = true := scan_chunk_13
  have h14 : scanHighUntil 88749999 83125000 = true := scan_chunk_14
  have h15 : scanHighUntil 94374999 88750000 = true := scan_chunk_15
  have h16 : scanHighUntil 99999999 94375000 = true := scan_chunk_16
  have h02' := scanHighUntil_split (lo := 10000000) (mid := 15624999)
    (hi := 21249999) (by omega) (by omega) h01 h02
  have h03' := scanHighUntil_split (lo := 10000000) (mid := 21249999)
    (hi := 26874999) (by omega) (by omega) h02' h03
  have h04' := scanHighUntil_split (lo := 10000000) (mid := 26874999)
    (hi := 32499999) (by omega) (by omega) h03' h04
  have h05' := scanHighUntil_split (lo := 10000000) (mid := 32499999)
    (hi := 38124999) (by omega) (by omega) h04' h05
  have h06' := scanHighUntil_split (lo := 10000000) (mid := 38124999)
    (hi := 43749999) (by omega) (by omega) h05' h06
  have h07' := scanHighUntil_split (lo := 10000000) (mid := 43749999)
    (hi := 49374999) (by omega) (by omega) h06' h07
  have h08' := scanHighUntil_split (lo := 10000000) (mid := 49374999)
    (hi := 54999999) (by omega) (by omega) h07' h08
  have h09' := scanHighUntil_split (lo := 10000000) (mid := 54999999)
    (hi := 60624999) (by omega) (by omega) h08' h09
  have h10' := scanHighUntil_split (lo := 10000000) (mid := 60624999)
    (hi := 66249999) (by omega) (by omega) h09' h10
  have h11' := scanHighUntil_split (lo := 10000000) (mid := 66249999)
    (hi := 71874999) (by omega) (by omega) h10' h11
  have h12' := scanHighUntil_split (lo := 10000000) (mid := 71874999)
    (hi := 77499999) (by omega) (by omega) h11' h12
  have h13' := scanHighUntil_split (lo := 10000000) (mid := 77499999)
    (hi := 83124999) (by omega) (by omega) h12' h13
  have h14' := scanHighUntil_split (lo := 10000000) (mid := 83124999)
    (hi := 88749999) (by omega) (by omega) h13' h14
  have h15' := scanHighUntil_split (lo := 10000000) (mid := 88749999)
    (hi := 94374999) (by omega) (by omega) h14' h15
  have h16' := scanHighUntil_split (lo := 10000000) (mid := 94374999)
    (hi := 99999999) (by omega) (by omega) h15' h16
  simpa [scan16, block] using h16'

theorem exhaustive_length16 : ∀ n, ¬ length16Hit n := by
  intro n h
  exact length16_no_hit_of_scan scan16_no_candidate h

end A059795Exhaustive
