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

end Paper12
