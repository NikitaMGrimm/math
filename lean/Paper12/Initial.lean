import Paper12.Enumeration

namespace Paper12

/-- Each row records a proposed floor logarithm at the current length and the next length. -/
private def rows : List (Nat × Nat) :=
  [(9,7), (19,10), (29,13), (39,32), (102,35), (112,38), (122,41),
   (132,60), (195,63), (205,66), (215,69), (225,72), (235,91), (298,94),
   (308,97), (318,100), (328,119), (391,122), (401,125), (411,128), (421,131),
   (431,150), (494,153), (504,156), (514,159), (524,178), (587,181), (597,184),
   (607,187), (617,206), (680,209), (690,212), (700,215), (710,218), (720,237),
   (783,240), (793,243), (803,246), (813,265), (876,268), (886,271), (896,274),
   (906,277), (916,296), (979,299), (989,302), (999,305), (1009,324), (1072,327),
   (1082,330), (1092,333), (1102,352), (1165,355), (1175,358), (1185,361), (1195,364),
   (1205,383), (1268,386), (1278,389), (1288,392), (1298,411), (1361,414), (1371,417),
   (1381,420), (1391,423), (1401,442), (1464,445), (1474,448), (1484,451), (1494,470),
   (1557,473), (1567,476), (1577,479), (1587,498), (1650,501), (1660,504), (1670,507),
   (1680,510), (1690,529), (1753,532), (1763,535), (1773,538), (1783,557), (1846,560),
   (1856,563), (1866,566), (1876,569), (1886,588), (1949,591), (1959,594), (1969,597),
   (1979,616), (2042,619), (2052,622), (2062,625), (2072,628), (2082,644)]

private def stepOK (k m v : Nat) : Bool :=
  let p := 10^(k-1)
  let q := 2^m
  decide (q ≤ p ∧ p < 2*q ∧
    v = k + (if 1152*q ≤ 625*p then 3 else if 5^16*p < 2^38*q then 16 else 19))

private def traceOK (k : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (m,v)::rest => stepOK k m v && traceOK v rest

private theorem step_sound {k m v i : Nat} (hi : 1 ≤ i) (hk : a341282 i = k)
    (h : stepOK k m v = true) : a341282 (i+1) = v := by
  have cert := of_decide_eq_true h
  have hl := certified_log (m := m) (n := 10^(k-1))
    ⟨cert.1, by simpa [Nat.pow_succ'] using cert.2.1⟩
  rw [enum_return hi, hk]
  simpa [gapAt, hl] using cert.2.2.symm

private theorem trace_sound (rs : List (Nat × Nat)) {k i : Nat} (hi : 1 ≤ i)
    (hk : a341282 i = k) (hc : traceOK k rs = true) {t m v : Nat}
    (row : rs[t]? = some (m,v)) : a341282 (i+1+t) = v := by
  induction rs generalizing k i t with
  | nil => simp at row
  | cons r rs ih =>
    obtain ⟨a,b⟩ := r
    simp only [traceOK, Bool.and_eq_true] at hc
    obtain ⟨h₁,h₂⟩ := hc
    have next := step_sound hi hk h₁
    cases t with
    | zero => simp_all
    | succ t => simpa only [Nat.add_right_comm (i+1) 1 t] using ih (by omega) next h₂ row

private theorem good_trace : traceOK 4 rows = true := by decide +kernel

private def listed (i : Nat) : Nat :=
  if i < 2 then 4*i else (rows[i-2]?.getD (0,0)).2

private theorem listed_correct (i : Nat) (hi : i ≤ 98) : a341282 i = listed i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => exact enum_first
    | succ t =>
      have len : rows.length = 97 := by decide
      have ht : t < rows.length := by omega
      have row := List.getElem?_eq_getElem ht
      cases h : rows[t] with
      | mk m v =>
       rw [h] at row
       have eq := trace_sound rows (i := 1) (by decide) enum_first good_trace row
       change a341282 (t+2) = listed (t+2)
       unfold listed
       rw [if_neg (by omega), Nat.add_sub_cancel, row]
       simpa only [Nat.add_comm 2 t] using eq

theorem initial_lengths :
    a341282 1 = 4 ∧ a341282 2 = 7 ∧ a341282 3 = 10 ∧
    a341282 4 = 13 ∧ a341282 5 = 32 ∧ a341282 75 = 498 ∧
    a341282 97 = 628 ∧ a341282 98 = 644 := by
  repeat' apply And.intro
  all_goals rw [listed_correct _ (by decide)]; decide

theorem first_difference : a342363 1 = 3 := by
  unfold a342363; rw [listed_correct 1 (by decide), listed_correct 2 (by decide)]; decide

theorem zero_conventions :
    digitsBase 2 0 = [0] ∧ digitsBase 10 0 = [0] ∧
    ¬ IsA181929 0 ∧ ¬ IsA341282 0 ∧ a341282 0 = 0 ∧ a342363 0 = 4 := by
  refine ⟨by simp [digitsBase], by simp [digitsBase], fun h => ?_, fun h => ?_, rfl, ?_⟩
  · have := h.1; omega
  · have := h.1; omega
  · change a341282 1 - 0 = 4; simpa using enum_first

theorem difference_97 : a342363 97 = 16 := by
  unfold a342363; rw [listed_correct 97 (by decide), listed_correct 98 (by decide)]; decide

private theorem checked_early : (List.range 96).all (fun j =>
    let g := listed (j+2) - listed (j+1)
    decide (g = 3 ∨ g = 19)) = true := by decide +kernel

theorem before_97 (i : Nat) (hi : 1 ≤ i) (hl : i ≤ 96) :
    a342363 i = 3 ∨ a342363 i = 19 := by
  have early := List.all_eq_true.mp checked_early (i-1) (List.mem_range.mpr (by omega))
  have h := of_decide_eq_true early
  rw [show i-1+2 = i+1 by omega, Nat.sub_add_cancel hi] at h
  simpa only [a342363, listed_correct (i+1) (by omega), listed_correct i (by omega)] using h

end Paper12
