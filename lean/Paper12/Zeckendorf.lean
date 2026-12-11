import Std

namespace Paper12

/-!  Finite admissible words in binary and Zeckendorf numeration.

The list `admissibleWords r` is the lexicographically ordered list of all
length-`r` words with digits zero and one and no adjacent ones.  Its second
interpretation uses the Fibonacci weights `F₂, ..., F_{r+1}`.  The main
theorems below identify the finite interval represented by these words and
the rank shift for words beginning with one.
-/

def fibonacci : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibonacci (n + 1) + fibonacci n

@[simp] theorem fibonacci_zero : fibonacci 0 = 0 := rfl
@[simp] theorem fibonacci_one : fibonacci 1 = 1 := rfl
@[simp] theorem fibonacci_succ_succ (n : Nat) :
    fibonacci (n + 2) = fibonacci (n + 1) + fibonacci n := rfl

theorem fibonacci_succ_le (n : Nat) :
    fibonacci n ≤ fibonacci (n + 1) := by
  cases n with
  | zero => simp [fibonacci]
  | succ n =>
      cases n with
      | zero => simp [fibonacci]
      | succ n =>
          have hnext : fibonacci (n + 3) =
              fibonacci (n + 2) + fibonacci (n + 1) := by
            rw [show n + 3 = (n + 1) + 2 by omega, fibonacci_succ_succ]
          have hleft : n + 1 + 1 = n + 2 := by omega
          rw [hleft, hnext]
          omega

theorem fibonacci_add_mono (a d : Nat) :
    fibonacci a ≤ fibonacci (a + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep := fibonacci_succ_le (a + d)
      have hsum : a + (d + 1) = a + d + 1 := by omega
      rw [hsum]
      exact Nat.le_trans ih hstep

theorem fibonacci_mono {a b : Nat} (hab : a ≤ b) :
    fibonacci a ≤ fibonacci b := by
  calc
    fibonacci a ≤ fibonacci (a + (b - a)) := fibonacci_add_mono a (b - a)
    _ = fibonacci b := by congr 1; omega

def admissibleWords : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [[0], [1]]
  | r + 2 =>
      (admissibleWords (r + 1)).map (fun w => 0 :: w) ++
        (admissibleWords r).map (fun w => 1 :: 0 :: w)

def binaryValue : List Nat → Nat
  | [] => 0
  | d :: ds => d * 2^ds.length + binaryValue ds

def zeckendorfValue : List Nat → Nat
  | [] => 0
  | d :: ds => d * fibonacci (ds.length + 2) + zeckendorfValue ds

theorem binaryValue_zero (w : List Nat) : binaryValue (0 :: w) = binaryValue w := by
  simp [binaryValue]

theorem binaryValue_one_zero (w : List Nat) :
    binaryValue (1 :: 0 :: w) = 2^(w.length + 1) + binaryValue w := by
  simp [binaryValue, Nat.pow_succ', Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem zeckendorfValue_zero (w : List Nat) :
    zeckendorfValue (0 :: w) = zeckendorfValue w := by
  simp [zeckendorfValue]

theorem zeckendorfValue_one_zero (w : List Nat) :
    zeckendorfValue (1 :: 0 :: w) = fibonacci (w.length + 3) + zeckendorfValue w := by
  simp [zeckendorfValue, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

def zeroWord (k : Nat) : List Nat := List.replicate k 0

def shiftedZeckendorfValue (w : List Nat) (k : Nat) : Nat :=
  zeckendorfValue (w ++ zeroWord k)

def lastDigit (w : List Nat) : Nat := w.getLast?.getD 0

def suffixWidth (e k : Nat) : Nat :=
  if e = 1 then fibonacci (k + 1) else fibonacci (k + 2)

def continuationWords (e k : Nat) : List (List Nat) :=
  match k with
  | 0 => [[]]
  | k + 1 =>
      if e = 1 then
        (admissibleWords k).map (fun w => 0 :: w)
      else
        admissibleWords (k + 1)

def prefixCompletions (w : List Nat) (k : Nat) : List (List Nat) :=
  (continuationWords (lastDigit w) k).map (fun t => w ++ t)

def hasZeckendorfPrefix (w : List Nat) (k v : Nat) : Prop :=
  ∃ t, t ∈ continuationWords (lastDigit w) k ∧
    zeckendorfValue (w ++ t) = v

def prefixWidth (w : List Nat) (k : Nat) : Nat :=
  suffixWidth (lastDigit w) k

theorem zeroWord_length (k : Nat) : (zeroWord k).length = k := by
  simp [zeroWord]

theorem zeckendorfValue_zeroWord (k : Nat) :
    zeckendorfValue (zeroWord k) = 0 := by
  induction k with
  | zero => simp [zeroWord, zeckendorfValue]
  | succ k ih =>
      simpa [zeroWord, List.replicate_succ, zeckendorfValue] using ih

theorem zeckendorfValue_append (xs ys : List Nat) :
    zeckendorfValue (xs ++ ys) =
      zeckendorfValue (xs ++ zeroWord ys.length) + zeckendorfValue ys := by
  induction xs with
  | nil => simp [zeckendorfValue_zeroWord]
  | cons d xs ih =>
      simp only [List.cons_append, zeckendorfValue, List.length_append]
      rw [zeroWord_length]
      rw [ih]
      simp [Nat.add_assoc]

private theorem nat_two_step
    (P : Nat → Prop) (h0 : P 0) (h1 : P 1)
    (hs : ∀ n, P n → P (n + 1) → P (n + 2)) : ∀ n, P n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => exact h0
      | succ n =>
          cases n with
          | zero => exact h1
          | succ n =>
              exact hs n (ih n (by omega)) (ih (n + 1) (by omega))

theorem admissibleWords_length (r : Nat) :
    (admissibleWords r).length = fibonacci (r + 2) := by
  refine nat_two_step (P := fun r =>
      (admissibleWords r).length = fibonacci (r + 2)) ?_ ?_ ?_ r
  · simp [admissibleWords]
  · simp [admissibleWords]
  · intro r hr hr'
    simp only [admissibleWords, List.length_append, List.length_map, hr, hr',
      fibonacci_succ_succ]

theorem admissibleWords_mem_length {r : Nat} {w : List Nat}
    (hw : w ∈ admissibleWords r) : w.length = r := by
  have hall : ∀ r, ∀ w, w ∈ admissibleWords r → w.length = r := by
    refine nat_two_step (P := fun r =>
        ∀ w, w ∈ admissibleWords r → w.length = r) ?_ ?_ ?_
    · intro w hw
      simp only [admissibleWords, List.mem_singleton] at hw
      subst w
      rfl
    · intro w hw
      have hw' : w = [0] ∨ w = [1] := by
        simpa [admissibleWords] using hw
      rcases hw' with rfl | rfl <;> rfl
    · intro r hr hr' w hw
      rw [admissibleWords] at hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        have hvlen := hr' v hv
        simp only [List.length_cons]
        omega
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        have hvlen := hr v hv
        simp only [List.length_cons]
        omega
  exact hall r w hw

private theorem map_congr_mem {α β : Type} (f g : α → β) (ws : List α)
    (h : ∀ w, w ∈ ws → f w = g w) : ws.map f = ws.map g := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      rw [List.map_cons, List.map_cons, h w (by simp), ih]
      intro v hv
      exact h v (by simp [hv])

theorem binaryValue_map_zero (ws : List (List Nat)) :
    ws.map (fun w => binaryValue (0 :: w)) = ws.map binaryValue := by
  simp [binaryValue_zero]

theorem zeckendorfValue_map_zero (ws : List (List Nat)) :
    ws.map (fun w => zeckendorfValue (0 :: w)) = ws.map zeckendorfValue := by
  simp [zeckendorfValue_zero]

theorem map_add_range (a n : Nat) :
    (List.range n).map (fun x => a + x) = List.range' a n 1 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.range'_concat]
      simp only [List.map_cons, List.map_nil, List.map_append]
      rw [ih (a := a)]
      simp [Nat.add_assoc]

theorem range_append_range' (a n : Nat) :
    List.range a ++ List.range' a n 1 = List.range (a + n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
      rw [List.range'_succ]
      change List.range a ++ ([a] ++ List.range' (a + 1) n 1) = _
      rw [← List.append_assoc, ← List.range_succ]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (a := a + 1)

theorem zeckendorfValue_map_words (r : Nat) :
    (admissibleWords r).map zeckendorfValue = List.range (fibonacci (r + 2)) := by
  refine nat_two_step (P := fun r =>
      (admissibleWords r).map zeckendorfValue = List.range (fibonacci (r + 2)))
    ?_ ?_ ?_ r
  · decide
  · decide
  · intro r hr hr'
    rw [admissibleWords, List.map_append, List.map_map, List.map_map]
    change (admissibleWords (r + 1)).map (fun w => zeckendorfValue (0 :: w)) ++
      (admissibleWords r).map (fun w => zeckendorfValue (1 :: 0 :: w)) = _
    rw [zeckendorfValue_map_zero, hr']
    have hconst := map_congr_mem
      (fun w => zeckendorfValue (1 :: 0 :: w))
      (fun w => fibonacci (r + 3) + zeckendorfValue w)
      (admissibleWords r)
      (fun w hw => by
        change zeckendorfValue (1 :: 0 :: w) =
          fibonacci (r + 3) + zeckendorfValue w
        rw [zeckendorfValue_one_zero, admissibleWords_mem_length hw])
    rw [hconst]
    calc
      List.range (fibonacci (r + 3)) ++
          (admissibleWords r).map (fun w => fibonacci (r + 3) + zeckendorfValue w) =
          List.range (fibonacci (r + 3)) ++
            ((admissibleWords r).map zeckendorfValue).map
              (fun x => fibonacci (r + 3) + x) := by
        congr 1
        symm
        rw [List.map_map]
        rfl
      _ = List.range (fibonacci (r + 3)) ++
          (List.range (fibonacci (r + 2))).map
            (fun x => fibonacci (r + 3) + x) := by rw [hr]
      _ = List.range (fibonacci (r + 2 + 2)) := by
        rw [map_add_range, range_append_range']
        congr 1

theorem continuationWords_mem_length {e k : Nat} {t : List Nat}
    (ht : t ∈ continuationWords e k) : t.length = k := by
  cases k with
  | zero =>
      have ht' : t = [] := by simpa [continuationWords] using ht
      subst t
      rfl
  | succ k =>
      by_cases he : e = 1
      · rw [continuationWords, if_pos he] at ht
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        have hvlen := admissibleWords_mem_length hv
        simp only [List.length_cons]
        omega
      · rw [continuationWords, if_neg he] at ht
        exact admissibleWords_mem_length ht

theorem continuationValues_zero (k : Nat) :
    (continuationWords 0 k).map zeckendorfValue =
      List.range (fibonacci (k + 2)) := by
  cases k with
  | zero => decide
  | succ k =>
      simpa [continuationWords] using zeckendorfValue_map_words (k + 1)

theorem continuationValues_one (k : Nat) :
    (continuationWords 1 k).map zeckendorfValue =
      List.range (fibonacci (k + 1)) := by
  cases k with
  | zero => decide
  | succ k =>
      rw [continuationWords]
      simp only [if_true, List.map_map]
      change (admissibleWords k).map (fun w => zeckendorfValue (0 :: w)) = _
      rw [zeckendorfValue_map_zero, zeckendorfValue_map_words]

theorem suffixWidth_zero (k : Nat) :
    suffixWidth 0 k = fibonacci (k + 2) := by
  simp [suffixWidth]

theorem suffixWidth_one (k : Nat) :
    suffixWidth 1 k = fibonacci (k + 1) := by
  simp [suffixWidth]

theorem suffixWidth_eq (e k : Nat) (he : e = 0 ∨ e = 1) :
    suffixWidth e k = fibonacci (k + 2 - e) := by
  rcases he with rfl | rfl
  · simp [suffixWidth]
  · simp [suffixWidth]

theorem continuationValues {e k : Nat} (he : e = 0 ∨ e = 1) :
    (continuationWords e k).map zeckendorfValue =
      List.range (suffixWidth e k) := by
  rcases he with rfl | rfl
  · simpa [suffixWidth] using continuationValues_zero k
  · simpa [suffixWidth] using continuationValues_one k

theorem mem_range'_one_iff (a n v : Nat) :
    v ∈ List.range' a n 1 ↔ a ≤ v ∧ v < a + n := by
  constructor
  · intro h
    obtain ⟨i, hi, hvalue⟩ := List.mem_range'.mp h
    omega
  · rintro ⟨hlo, hhi⟩
    apply List.mem_range'.mpr
    refine ⟨v - a, ?_, ?_⟩
    · omega
    · omega

theorem prefixCylinder_values {w : List Nat} {k : Nat}
    (hbit : lastDigit w = 0 ∨ lastDigit w = 1) :
    (prefixCompletions w k).map zeckendorfValue =
      List.range' (shiftedZeckendorfValue w k) (prefixWidth w k) 1 := by
  unfold prefixCompletions
  rw [List.map_map]
  change (continuationWords (lastDigit w) k).map
      (fun t => zeckendorfValue (w ++ t)) = _
  have hconst := map_congr_mem
    (fun t => zeckendorfValue (w ++ t))
    (fun t => shiftedZeckendorfValue w k + zeckendorfValue t)
    (continuationWords (lastDigit w) k)
    (fun t ht => by
      have htlen := continuationWords_mem_length ht
      calc
        zeckendorfValue (w ++ t) =
            zeckendorfValue (w ++ zeroWord t.length) + zeckendorfValue t :=
          zeckendorfValue_append w t
        _ = shiftedZeckendorfValue w k + zeckendorfValue t := by
          rw [htlen]
          rfl)
  calc
    (continuationWords (lastDigit w) k).map
        (fun t => zeckendorfValue (w ++ t)) =
        (continuationWords (lastDigit w) k).map
          (fun t => shiftedZeckendorfValue w k + zeckendorfValue t) := hconst
    _ = ((continuationWords (lastDigit w) k).map zeckendorfValue).map
          (fun x => shiftedZeckendorfValue w k + x) := by
      symm
      rw [List.map_map]
      rfl
    _ = (List.range (prefixWidth w k)).map
          (fun x => shiftedZeckendorfValue w k + x) := by
      rw [continuationValues hbit]
      rfl
    _ = List.range' (shiftedZeckendorfValue w k) (prefixWidth w k) 1 := by
      rw [map_add_range]

theorem hasZeckendorfPrefix_iff_interval {w : List Nat} {k v : Nat}
    (hbit : lastDigit w = 0 ∨ lastDigit w = 1) :
    hasZeckendorfPrefix w k v ↔
      shiftedZeckendorfValue w k ≤ v ∧
        v < shiftedZeckendorfValue w k + prefixWidth w k := by
  constructor
  · rintro ⟨t, ht, hvalue⟩
    have hm : v ∈ (prefixCompletions w k).map zeckendorfValue := by
      apply List.mem_map.mpr
      exact ⟨w ++ t, List.mem_map_of_mem ht, hvalue⟩
    rw [prefixCylinder_values hbit] at hm
    exact (mem_range'_one_iff _ _ _).mp hm
  · intro hv
    have hm : v ∈ (prefixCompletions w k).map zeckendorfValue := by
      rw [prefixCylinder_values hbit]
      exact (mem_range'_one_iff _ _ _).mpr hv
    obtain ⟨c, hc, hcv⟩ := List.mem_map.mp hm
    obtain ⟨t, ht, htc⟩ := List.mem_map.mp hc
    subst c
    exact ⟨t, ht, hcv⟩

def leadingOneWords (m : Nat) : List (List Nat) :=
  if m = 0 then [[1]]
  else (admissibleWords (m - 1)).map (fun w => 1 :: 0 :: w)

theorem leadingOneWords_zero : leadingOneWords 0 = [[1]] := by
  simp [leadingOneWords]

theorem leadingOneWords_succ (m : Nat) :
    leadingOneWords (m + 1) =
      (admissibleWords m).map (fun w => 1 :: 0 :: w) := by
  simp [leadingOneWords]

theorem leadingOneWords_length (m : Nat) :
    (leadingOneWords m).length = fibonacci (m + 1) := by
  cases m with
  | zero => simp [leadingOneWords]
  | succ m =>
      rw [leadingOneWords_succ, List.length_map, admissibleWords_length]

theorem leadingOneWords_mem_length {m : Nat} {w : List Nat}
    (hw : w ∈ leadingOneWords m) : w.length = m + 1 := by
  cases m with
  | zero =>
      have hw' : w = [1] := by simpa [leadingOneWords] using hw
      subst w
      rfl
  | succ m =>
      rw [leadingOneWords_succ] at hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have hvlen := admissibleWords_mem_length hv
      simp only [List.length_cons]
      omega

theorem leadingOneWords_binary_values_zero :
    (leadingOneWords 0).map binaryValue = [1] := by
  decide

theorem leadingOneWords_binary_values_succ (m : Nat) :
    (leadingOneWords (m + 1)).map binaryValue =
      (admissibleWords m).map (fun w => 2^(m + 1) + binaryValue w) := by
  rw [leadingOneWords_succ, List.map_map]
  change (admissibleWords m).map (fun w => binaryValue (1 :: 0 :: w)) = _
  have hconst := map_congr_mem
    (fun w => binaryValue (1 :: 0 :: w))
    (fun w => 2^(m + 1) + binaryValue w)
    (admissibleWords m)
    (fun w hw => by
      change binaryValue (1 :: 0 :: w) = 2^(m + 1) + binaryValue w
      rw [binaryValue_one_zero, admissibleWords_mem_length hw])
  exact hconst

theorem leadingOneWords_zeckendorf_values (m : Nat) :
    (leadingOneWords m).map zeckendorfValue =
      List.range' (fibonacci (m + 2)) (fibonacci (m + 1)) 1 := by
  cases m with
  | zero => simp [leadingOneWords, zeckendorfValue, fibonacci]
  | succ m =>
      rw [leadingOneWords_succ, List.map_map]
      change (admissibleWords m).map (fun w => zeckendorfValue (1 :: 0 :: w)) = _
      have hconst := map_congr_mem
        (fun w => zeckendorfValue (1 :: 0 :: w))
        (fun w => fibonacci (m + 3) + zeckendorfValue w)
        (admissibleWords m)
        (fun w hw => by
          change zeckendorfValue (1 :: 0 :: w) =
            fibonacci (m + 3) + zeckendorfValue w
          rw [zeckendorfValue_one_zero, admissibleWords_mem_length hw])
      rw [hconst]
      calc
        (admissibleWords m).map (fun w => fibonacci (m + 3) + zeckendorfValue w) =
            ((admissibleWords m).map zeckendorfValue).map
              (fun x => fibonacci (m + 3) + x) := by
              symm
              rw [List.map_map]
              rfl
        _ = List.range' (fibonacci (m + 3)) (fibonacci (m + 2)) 1 := by
          rw [← map_add_range, zeckendorfValue_map_words]
        _ = List.range' (fibonacci (m + 1 + 2)) (fibonacci (m + 1 + 1)) 1 := by
          congr 1 <;> omega

theorem admissibleWords_finite_bijection (r : Nat) :
    (admissibleWords r).length = fibonacci (r + 2) ∧
      (admissibleWords r).map zeckendorfValue = List.range (fibonacci (r + 2)) := by
  exact ⟨admissibleWords_length r, zeckendorfValue_map_words r⟩

theorem leadingOne_rank_shift (m j : Nat) (hj : j < fibonacci (m + 1)) :
    (leadingOneWords m)[j]?.map zeckendorfValue =
      some (fibonacci (m + 2) + j) := by
  rw [← List.getElem?_map, leadingOneWords_zeckendorf_values,
    List.getElem?_range' (step := 1) hj]
  simp

theorem zeckendorf_rank_examples :
    (admissibleWords 4).map zeckendorfValue = [0, 1, 2, 3, 4, 5, 6, 7] ∧
      (leadingOneWords 4)[0]?.map zeckendorfValue = some 8 ∧
      (leadingOneWords 4)[4]?.map zeckendorfValue = some 12 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · simpa using leadingOne_rank_shift 4 0 (by decide)
  · simpa using leadingOne_rank_shift 4 4 (by decide)

def alternatingValue (r : Nat) : Nat := 2^(r + 1) / 3

def unscaledIntervalCondition (m k : Nat) : Prop :=
  fibonacci (m + k + 2) ≤ 2^m ∧
    alternatingValue (m + 1) < fibonacci (m + k + 3)

def unscaledIntervalHit (m k : Nat) : Bool :=
  decide (fibonacci (m + k + 2) ≤ 2^m ∧
    alternatingValue (m + 1) < fibonacci (m + k + 3))

theorem unscaledIntervalHit_true_iff (m k : Nat) :
    unscaledIntervalHit m k = true ↔ unscaledIntervalCondition m k := by
  simp [unscaledIntervalHit, unscaledIntervalCondition]

def boundedUnscaledBlockSuccess (m bound : Nat) : Bool :=
  (List.range bound).any (unscaledIntervalHit m)

def boundedUnscaledBlockSuccessCondition (m bound : Nat) : Prop :=
  ∃ k, k < bound ∧ unscaledIntervalCondition m k

theorem boundedUnscaledBlockSuccess_true_iff (m bound : Nat) :
    boundedUnscaledBlockSuccess m bound = true ↔
      boundedUnscaledBlockSuccessCondition m bound := by
  simp [boundedUnscaledBlockSuccess, boundedUnscaledBlockSuccessCondition,
    unscaledIntervalHit, unscaledIntervalCondition]

def unscaledBlockSuccess (m : Nat) : Prop :=
  ∃ k, unscaledIntervalCondition m k

theorem fibonacci_70_gt : 2^40 < fibonacci 70 := by
  decide

theorem unscaledInterval_no_large_suffix {m k : Nat}
    (hmlo : 4 ≤ m) (hmhi : m ≤ 40) (hk : 64 ≤ k) :
    ¬ fibonacci (m + k + 2) ≤ 2^m := by
  intro h
  have hindex : 70 ≤ m + k + 2 := by omega
  have hfib := fibonacci_mono hindex
  have hpow : 2^m ≤ 2^40 := Nat.pow_le_pow_right (by decide) hmhi
  have h70 := fibonacci_70_gt
  omega

theorem unscaledBlockSuccess_iff_bounded {m : Nat}
    (hmlo : 4 ≤ m) (hmhi : m ≤ 40) :
    unscaledBlockSuccess m ↔ boundedUnscaledBlockSuccess m 64 = true := by
  constructor
  · rintro ⟨k, hk⟩
    apply (boundedUnscaledBlockSuccess_true_iff m 64).mpr
    have hklt : k < 64 := by
      by_cases hlt : k < 64
      · exact hlt
      · exfalso
        exact (unscaledInterval_no_large_suffix hmlo hmhi (by omega)) hk.1
    exact ⟨k, hklt, hk⟩
  · intro h
    obtain ⟨k, hk, hcondition⟩ :=
      (boundedUnscaledBlockSuccess_true_iff m 64).mp h
    exact ⟨k, hcondition⟩

def finiteBlockSuccess40 (m : Nat) : Bool :=
  if m < 4 then
    decide (m = 0 ∨ m = 1 ∨ m = 3)
  else
    boundedUnscaledBlockSuccess m 64

theorem finiteBlockSuccess40_true_iff {m : Nat}
    (hmlo : 4 ≤ m) (hmhi : m ≤ 40) :
    finiteBlockSuccess40 m = true ↔ unscaledBlockSuccess m := by
  have hnot : ¬ m < 4 := by omega
  rw [finiteBlockSuccess40, if_neg hnot]
  exact (unscaledBlockSuccess_iff_bounded hmlo hmhi).symm

theorem prefix_interval_example :
    hasZeckendorfPrefix [1, 0, 1] 2 11 ∧
      hasZeckendorfPrefix [1, 0, 1] 2 12 ∧
      ¬ hasZeckendorfPrefix [1, 0, 1] 2 13 ∧
      shiftedZeckendorfValue [1, 0, 1] 2 = 11 ∧
      prefixWidth [1, 0, 1] 2 = 2 := by
  have h11 := hasZeckendorfPrefix_iff_interval
    (w := [1, 0, 1]) (k := 2) (v := 11) (by decide)
  have h12 := hasZeckendorfPrefix_iff_interval
    (w := [1, 0, 1]) (k := 2) (v := 12) (by decide)
  have h13 := hasZeckendorfPrefix_iff_interval
    (w := [1, 0, 1]) (k := 2) (v := 13) (by decide)
  refine ⟨h11.mpr (by decide), h12.mpr (by decide), ?_, by decide, by decide⟩
  intro h
  have hh := h13.mp h
  have hstart : shiftedZeckendorfValue [1, 0, 1] 2 = 11 := by decide
  have hwidth : prefixWidth [1, 0, 1] 2 = 2 := by decide
  rw [hstart, hwidth] at hh
  omega

theorem initial_block_prefix_certificate :
    hasZeckendorfPrefix [1] 0 1 ∧
      hasZeckendorfPrefix [1, 0] 0 2 ∧
      hasZeckendorfPrefix [1, 0, 0, 0] 1 8 := by
  have h1 := hasZeckendorfPrefix_iff_interval
    (w := [1]) (k := 0) (v := 1) (by decide)
  have h2 := hasZeckendorfPrefix_iff_interval
    (w := [1, 0]) (k := 0) (v := 2) (by decide)
  have h8 := hasZeckendorfPrefix_iff_interval
    (w := [1, 0, 0, 0]) (k := 1) (v := 8) (by decide)
  exact ⟨h1.mpr (by decide), h2.mpr (by decide), h8.mpr (by decide)⟩

def finiteSuccessfulBlocks40 : List Nat :=
  (List.range 41).filter finiteBlockSuccess40

def successiveDifferences : List Nat → List Nat
  | a :: b :: rest => (b - a) :: successiveDifferences (b :: rest)
  | _ => []

theorem finite_successful_blocks40 :
    finiteSuccessfulBlocks40 =
      [0, 1, 3, 6, 8, 10, 13, 15, 17, 19, 22, 24, 26, 28, 31, 33, 35, 40] := by
  decide

theorem finite_gap_certificate :
    successiveDifferences finiteSuccessfulBlocks40 =
      [1, 2, 3, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 5] := by
  rw [finite_successful_blocks40]
  simp [successiveDifferences]

end Paper12
