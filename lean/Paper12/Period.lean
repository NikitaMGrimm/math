import Paper12.Enumeration
import Paper12.Rotation

namespace Paper12
open Rotation (power scale level)

private theorem pair_le {a b c d x y z w : Nat} (h : a*b ≤ c*d) (k : x*y ≤ z*w) :
    (a*x)*(b*y) ≤ (c*z)*(d*w) := by
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul h k

private theorem pair_lt {a b c d x y z w : Nat} (h : a*b < c*d) (k : x*y ≤ z*w)
    (pos : 0 < x*y) : (a*x)*(b*y) < (c*z)*(d*w) := by
  have hh := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h pos)
    (Nat.mul_le_mul_left (c*d) k)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh

/-- The narrow missing interval forces the same binary exponent increment on every
step of a fixed length connecting two missing lengths. -/
private theorem lift_fixed {h S : Nat} (first : IsA341282 (h+1))
    (last : IsA341282 (h+S+1)) :
    level (h+S) = level h + (if 2*power S < 3*scale S then level S else level S+1) := by
  let P := power h
  let Q := scale h
  let A := power S
  let B := scale S
  have init : 9*Q ≤ 5*P := (missing_succ_iff _).mp first
  have endpt : 9*scale (h+S) ≤ 5*power (h+S) := (missing_succ_iff _).mp last
  have hh : P < 2*Q := Rotation.power_lt_two_scale _
  have ss : A < 2*B := Rotation.power_lt_two_scale _
  have eq : power (h+S) = P*A := Nat.pow_add 10 h S
  rw [eq] at endpt
  have ltlog (e : Nat) (he : scale (h+S) < 2^e) : level (h+S) < e :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp he
  have lelog (e : Nat) (he : 2^e ≤ P*A) : e ≤ level (h+S) :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<10)))).mpr (show 2^e ≤ power (h+S) by rw [eq]; exact he)
  split
  next small =>
    change 2*A < 3*B at small
    have bound := pair_lt (show 1*P < 2*Q by omega) (Nat.le_of_lt small)
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0<10)) : 0 < 2*A)
    simp only [Nat.reduceMul] at bound
    have le := lelog (level h+level S) (by
      rw [Nat.pow_add]; exact Nat.mul_le_mul (Rotation.scale_le_power h) (Rotation.scale_le_power S))
    have lt := ltlog (level h+level S+1) (by
      rw [Nat.pow_succ', Nat.pow_add]; change scale (h+S) < 2*(Q*B); omega)
    omega
  next large =>
    change ¬ 2*A < 3*B at large
    have bound := pair_le init (Nat.le_of_not_gt large)
    simp only [Nat.reduceMul] at bound
    have le := lelog (level h+(level S+1)) (by
      rw [← Nat.add_assoc, Nat.pow_succ', Nat.pow_add]; change 2*(Q*B) ≤ P*A; omega)
    have upper := pair_lt (show 1*P < 2*Q by omega) (show 1*A ≤ 2*B by omega)
      (by simpa using Nat.pow_pos (by decide : 0 < 10) (n := S) : 0 < 1*A)
    simp only [Nat.reduceMul] at upper
    have lt : level (h+S) < level h + (level S+1) + 1 := by
      apply (Nat.log2_lt (n := power (h+S)) (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<10)))).mpr
      rw [eq, Nat.pow_succ', Nat.pow_add, Nat.pow_succ']
      change P*A < 2*(Q*(2*B))
      rw [Nat.mul_left_comm Q 2]; omega
    omega

private theorem no_progression (h S : Nat) (hs : 0 < S)
    (all : ∀ j, IsA341282 (h+S*j+1)) : False := by
  let t := if 2*power S < 3*scale S then level S else level S+1
  have levels (j : Nat) : level (h+S*j) = level h+t*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := lift_fixed (all j) (h := h+S*j) (S := S)
        (by simpa [Nat.mul_succ, Nat.add_assoc] using all (j+1))
      rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc, ← ih]
      exact step
  have bounds (j : Nat) :
      scale h*(2^t)^j ≤ power h*(power S)^j ∧ power h*(power S)^j < (2*scale h)*(2^t)^j := by
    have lo := Rotation.scale_le_power (h+S*j)
    have hi := Rotation.power_lt_two_scale (h+S*j)
    simpa only [scale, levels, power, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc] using And.intro lo hi
  have neq := Rotation.power_ne_two_pow hs t
  rcases Nat.lt_or_gt_of_ne neq with smaller | bigger
  · let j := power S * power h + 1
    have grow := Rotation.growth (C := power h) (N := j) (a := power S) (Nat.pow_pos (by decide : 0<10)) smaller
      (by dsimp [j]; omega)
    have qpos : 0 < scale h := Nat.pow_pos (by decide)
    have lower := Nat.mul_le_mul_right ((2^t)^j) qpos
    simp only [Nat.one_mul] at lower
    have := (bounds j).1; omega
  · let j := 2^t*(2*scale h)+1
    have grow := Rotation.growth (C := 2*scale h) (N := j) (Nat.pow_pos (by decide : 0<2)) bigger
      (by dsimp [j]; omega)
    have ppos : 0 < power h := Nat.pow_pos (by decide)
    have lower := Nat.mul_le_mul_right ((power S)^j) ppos
    simp only [Nat.one_mul] at lower
    have := (bounds j).2; omega

theorem not_eventually_periodic :
    ¬ ∃ N p : Nat, 0 < p ∧ ∀ i, N ≤ i → a342363 (i+p) = a342363 i := by
  rintro ⟨N,p,hp,period⟩
  let I := N+1
  let S := a341282 (I+p) - a341282 I
  have start := enum_strict (show I < I+p by omega)
  have hs : 0 < S := by dsimp [S]; omega
  have shift (j : Nat) : a341282 (I+j+p) = a341282 (I+j)+S := by
    induction j with
    | zero => simp only [Nat.add_zero]; dsimp [S]; omega
    | succ j ih =>
      have eq := period (I+j) (by dsimp [I]; omega)
      unfold a342363 at eq
      have left := (enum_step (I+j+p)).1
      have right := (enum_step (I+j)).1
      rw [show I+(j+1)+p = (I+j+p)+1 by omega, show I+(j+1) = I+j+1 by omega]
      omega
  have progression (j : Nat) : a341282 (I+p*j) = a341282 I + S*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, shift, ih, Nat.add_assoc]
  apply no_progression (a341282 I-1) S hs
  intro j
  have hm := enum_mem (i := I+p*j) (by dsimp [I]; omega)
  have pos : 0 < a341282 I := Nat.lt_of_lt_of_le (by dsimp [I]; omega) (enum_ge_index I)
  rw [progression] at hm
  rwa [show a341282 I-1+S*j+1 = a341282 I+S*j by omega]

end Paper12
