import Std

/-!
# Elementary integer core for Paper 5

This module formalizes the exact algebraic layer used by the hyperbolic-toral
Fourier-targets paper. It defines integer 2 by 2 matrices, natural powers,
determinants, traces, the Cayley--Hamilton identity, and the resulting power
recurrence. It also defines the integer lattice orbit of a matrix and checks
the coordinate recurrence for the cat matrix.

The development uses only Lean's bundled `Std` library. It does not formalize
hyperbolicity, eigenvalues, toral dynamics, shrinking-target estimates,
oscillatory integrals, Fourier decay, measures, or dimensions.
-/

namespace Paper5

/-- An explicit integer 2 by 2 matrix. -/
structure Matrix2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq, Repr

namespace Matrix2

/-- The zero matrix. -/
def zero : Matrix2 :=
  ⟨0, 0, 0, 0⟩

/-- The identity matrix. -/
def one : Matrix2 :=
  ⟨1, 0, 0, 1⟩

/-- Matrix addition. -/
def add (M N : Matrix2) : Matrix2 :=
  ⟨M.a11 + N.a11, M.a12 + N.a12, M.a21 + N.a21, M.a22 + N.a22⟩

/-- Additive inverse. -/
def neg (M : Matrix2) : Matrix2 :=
  ⟨-M.a11, -M.a12, -M.a21, -M.a22⟩

/-- Matrix subtraction. -/
def sub (M N : Matrix2) : Matrix2 :=
  add M (neg N)

/-- Scalar multiplication by an integer. -/
def smul (c : Int) (M : Matrix2) : Matrix2 :=
  ⟨c * M.a11, c * M.a12, c * M.a21, c * M.a22⟩

/-- Matrix multiplication. -/
def mul (M N : Matrix2) : Matrix2 :=
  ⟨M.a11 * N.a11 + M.a12 * N.a21,
    M.a11 * N.a12 + M.a12 * N.a22,
    M.a21 * N.a11 + M.a22 * N.a21,
    M.a21 * N.a12 + M.a22 * N.a22⟩

instance : Zero Matrix2 := ⟨zero⟩
instance : One Matrix2 := ⟨one⟩
instance : Add Matrix2 := ⟨add⟩
instance : Neg Matrix2 := ⟨neg⟩
instance : Sub Matrix2 := ⟨sub⟩
instance : Mul Matrix2 := ⟨mul⟩

/-- Natural powers of an integer matrix. -/
def pow (M : Matrix2) : Nat → Matrix2
  | 0 => 1
  | n + 1 => M * pow M n

instance : Pow Matrix2 Nat := ⟨pow⟩

/-- The determinant. -/
def det (M : Matrix2) : Int := M.a11 * M.a22 - M.a12 * M.a21

/-- The trace. -/
def trace (M : Matrix2) : Int := M.a11 + M.a22

@[ext] theorem ext {M N : Matrix2}
    (h11 : M.a11 = N.a11) (h12 : M.a12 = N.a12)
    (h21 : M.a21 = N.a21) (h22 : M.a22 = N.a22) : M = N := by
  cases M
  cases N
  simp_all

@[simp] theorem pow_zero (M : Matrix2) : M ^ 0 = 1 := rfl

@[simp] theorem pow_succ (M : Matrix2) (n : Nat) : M ^ (n + 1) = M * M ^ n := rfl

@[simp] theorem zero_a11 : (0 : Matrix2).a11 = 0 := rfl

@[simp] theorem zero_a12 : (0 : Matrix2).a12 = 0 := rfl

@[simp] theorem zero_a21 : (0 : Matrix2).a21 = 0 := rfl

@[simp] theorem zero_a22 : (0 : Matrix2).a22 = 0 := rfl

@[simp] theorem one_a11 : (1 : Matrix2).a11 = 1 := rfl

@[simp] theorem one_a12 : (1 : Matrix2).a12 = 0 := rfl

@[simp] theorem one_a21 : (1 : Matrix2).a21 = 0 := rfl

@[simp] theorem one_a22 : (1 : Matrix2).a22 = 1 := rfl

@[simp] theorem mul_a11 (M N : Matrix2) : (M * N).a11 = M.a11 * N.a11 + M.a12 * N.a21 := rfl

@[simp] theorem mul_a12 (M N : Matrix2) : (M * N).a12 = M.a11 * N.a12 + M.a12 * N.a22 := rfl

@[simp] theorem mul_a21 (M N : Matrix2) : (M * N).a21 = M.a21 * N.a11 + M.a22 * N.a21 := rfl

@[simp] theorem mul_a22 (M N : Matrix2) : (M * N).a22 = M.a21 * N.a12 + M.a22 * N.a22 := rfl

@[simp] theorem add_a11 (M N : Matrix2) : (M + N).a11 = M.a11 + N.a11 := rfl

@[simp] theorem add_a12 (M N : Matrix2) : (M + N).a12 = M.a12 + N.a12 := rfl

@[simp] theorem add_a21 (M N : Matrix2) : (M + N).a21 = M.a21 + N.a21 := rfl

@[simp] theorem add_a22 (M N : Matrix2) : (M + N).a22 = M.a22 + N.a22 := rfl

@[simp] theorem neg_a11 (M : Matrix2) : (-M).a11 = -M.a11 := rfl

@[simp] theorem neg_a12 (M : Matrix2) : (-M).a12 = -M.a12 := rfl

@[simp] theorem neg_a21 (M : Matrix2) : (-M).a21 = -M.a21 := rfl

@[simp] theorem neg_a22 (M : Matrix2) : (-M).a22 = -M.a22 := rfl

@[simp] theorem smul_a11 (c : Int) (M : Matrix2) : (smul c M).a11 = c * M.a11 := rfl

@[simp] theorem smul_a12 (c : Int) (M : Matrix2) : (smul c M).a12 = c * M.a12 := rfl

@[simp] theorem smul_a21 (c : Int) (M : Matrix2) : (smul c M).a21 = c * M.a21 := rfl

@[simp] theorem smul_a22 (c : Int) (M : Matrix2) : (smul c M).a22 = c * M.a22 := rfl

@[simp] theorem sub_a11 (M N : Matrix2) : (M - N).a11 = M.a11 - N.a11 := by rfl

@[simp] theorem sub_a12 (M N : Matrix2) : (M - N).a12 = M.a12 - N.a12 := by rfl

@[simp] theorem sub_a21 (M N : Matrix2) : (M - N).a21 = M.a21 - N.a21 := by rfl

@[simp] theorem sub_a22 (M N : Matrix2) : (M - N).a22 = M.a22 - N.a22 := by rfl

/-- Matrix multiplication is associative. -/
theorem mul_assoc (M N P : Matrix2) : (M * N) * P = M * (N * P) := by
  apply ext <;> simp [Int.add_mul, Int.mul_add] <;> ac_rfl

@[simp] theorem mul_one (M : Matrix2) : M * 1 = M := by
  apply ext <;> simp

@[simp] theorem one_mul (M : Matrix2) : 1 * M = M := by
  apply ext <;> simp

/-- Left multiplication distributes over subtraction. -/
theorem mul_sub (M N P : Matrix2) : M * (N - P) = M * N - M * P := by
  apply ext <;>
    simp only [mul_a11, mul_a12, mul_a21, mul_a22, sub_a11, sub_a12,
      sub_a21, sub_a22, Int.mul_sub]
  all_goals omega

/-- A scalar can be moved through a matrix product on the right. -/
theorem mul_smul (M N : Matrix2) (c : Int) : M * smul c N = smul c (M * N) := by
  apply ext <;>
    simp only [smul_a11, smul_a12, smul_a21, smul_a22, mul_a11, mul_a12,
      mul_a21, mul_a22, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  all_goals rw [← Int.mul_add]

/-- Determinants multiply. -/
theorem det_mul (M N : Matrix2) : det (M * N) = det M * det N := by
  change (M * N).a11 * (M * N).a22 - (M * N).a12 * (M * N).a21 =
    (M.a11 * M.a22 - M.a12 * M.a21) * (N.a11 * N.a22 - N.a12 * N.a21)
  rw [mul_a11, mul_a22, mul_a12, mul_a21]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.sub_eq_add_neg, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm,
    Int.add_left_comm]
  omega

/-- The trace of a product is invariant under swapping the factors. -/
theorem trace_mul_comm (M N : Matrix2) : trace (M * N) = trace (N * M) := by
  change (M * N).a11 + (M * N).a22 = (N * M).a11 + (N * M).a22
  rw [mul_a11, mul_a22, mul_a11, mul_a22]
  simp only [Int.mul_comm, Int.add_comm]
  ac_rfl

/-- Determinant of a power. -/
theorem det_pow (M : Matrix2) : ∀ n : Nat, det (M ^ n) = det M ^ n
  | 0 => by simp [det]
  | n + 1 => by
      rw [pow_succ, det_mul, det_pow, Int.pow_succ']

/-- The 2 by 2 Cayley--Hamilton identity over the integers. -/
theorem cayley_hamilton (M : Matrix2) :
    M * M = smul (trace M) M - smul (det M) (1 : Matrix2) := by
  apply ext <;>
    simp only [add_a11, add_a12, add_a21, add_a22, neg_a11, neg_a12,
      neg_a21, neg_a22, sub_a11, sub_a12, sub_a21, sub_a22, smul_a11, smul_a12,
      smul_a21, smul_a22, mul_a11, mul_a12, mul_a21, mul_a22, one_a11,
      one_a12, one_a21, one_a22, det, trace, Int.add_mul, Int.mul_add,
      Int.sub_mul, Int.mul_sub, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_neg,
      Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
      Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_one, Int.one_mul,
      Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero]
  all_goals omega

/-- Powers also multiply on the right by the base matrix. -/
theorem pow_succ_right (M : Matrix2) : ∀ n : Nat, M ^ (n + 1) = M ^ n * M
  | 0 => by simp
  | n + 1 => by
      calc
        M ^ (n + 1 + 1) = M * (M ^ n * M) := by
          rw [pow_succ, pow_succ_right]
        _ = (M * M ^ n) * M := (mul_assoc M (M ^ n) M).symm
        _ = (M ^ n * M) * M := by
          have hpow : M * M ^ n = M ^ n * M :=
            (pow_succ M n).symm.trans (pow_succ_right M n)
          rw [hpow]
        _ = M ^ (n + 1) * M := by
          exact congrArg (fun X => X * M) (pow_succ_right M n).symm

/-- The entries of every matrix power satisfy the characteristic recurrence. -/
theorem power_recurrence (M : Matrix2) (n : Nat) :
    M ^ (n + 2) = smul (trace M) (M ^ (n + 1)) -
      smul (det M) (M ^ n) := by
  calc
    M ^ (n + 2) = M ^ (n + 1) * M := by
      simpa [Nat.add_assoc] using pow_succ_right M (n + 1)
    _ = (M ^ n * M) * M := by rw [pow_succ_right M n]
    _ = M ^ n * (M * M) := by rw [mul_assoc]
    _ = M ^ n * (smul (trace M) M - smul (det M) (1 : Matrix2)) := by
      rw [cayley_hamilton]
    _ = M ^ n * smul (trace M) M - M ^ n * smul (det M) (1 : Matrix2) := by
      rw [mul_sub]
    _ = smul (trace M) (M ^ n * M) - smul (det M) (M ^ n * (1 : Matrix2)) := by
      rw [mul_smul, mul_smul]
    _ = smul (trace M) (M ^ (n + 1)) - smul (det M) (M ^ n) := by
      rw [pow_succ_right M n, mul_one]

end Matrix2

end Paper5

namespace Paper5

open Matrix2

/-- The cat matrix used in the paper's planar examples. -/
def cat : Matrix2 :=
  ⟨2, 1, 1, 1⟩

/-- The upper-left entry of a cat-matrix power. -/
def catEntry (n : Nat) : Int := (cat ^ n).a11

theorem cat_det : det cat = 1 := by decide

theorem cat_trace : trace cat = 3 := by decide

theorem cat_entry_recurrence (n : Nat) :
    catEntry (n + 2) = 3 * catEntry (n + 1) - catEntry n := by
  have h := congrArg (fun X : Matrix2 => X.a11) (power_recurrence cat n)
  simpa [catEntry, cat, trace, det] using h

end Paper5

namespace Paper5

/-- An integer lattice vector in the plane. -/
structure Vector2 where
  x : Int
  y : Int
  deriving DecidableEq, Repr

namespace Vector2

@[ext] theorem ext {u v : Vector2} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u
  cases v
  simp_all

end Vector2

namespace Matrix2

/-- The action of an integer matrix on an integer lattice vector. -/
def act (M : Matrix2) (v : Vector2) : Vector2 :=
  ⟨M.a11 * v.x + M.a12 * v.y, M.a21 * v.x + M.a22 * v.y⟩

/-- The forward lattice orbit generated by a matrix. -/
def orbit (M : Matrix2) (v : Vector2) : Nat → Vector2
  | 0 => v
  | n + 1 => act M (orbit M v n)

@[simp] theorem orbit_zero (M : Matrix2) (v : Vector2) : orbit M v 0 = v := rfl

@[simp] theorem orbit_succ (M : Matrix2) (v : Vector2) (n : Nat) :
    orbit M v (n + 1) = act M (orbit M v n) := rfl

theorem act_mul (M N : Matrix2) (v : Vector2) :
    act (M * N) v = act M (act N v) := by
  apply Vector2.ext <;>
    simp only [act, mul_a11, mul_a12, mul_a21, mul_a22]
  all_goals
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega

theorem orbit_eq_power (M : Matrix2) (v : Vector2) : ∀ n : Nat,
    orbit M v n = act (M ^ n) v
  | 0 => by simp [act, one_a11, one_a12, one_a21, one_a22]
  | n + 1 => by
      rw [orbit_succ, orbit_eq_power]
      rw [pow_succ]
      exact (act_mul M (M ^ n) v).symm

end Matrix2

/-- The cat map advances an integer lattice point by its matrix action. -/
def catOrbit (v : Vector2) (n : Nat) : Vector2 := Matrix2.orbit cat v n

theorem catOrbit_x_recurrence (v : Vector2) (n : Nat) :
    (catOrbit v (n + 2)).x = 3 * (catOrbit v (n + 1)).x - (catOrbit v n).x := by
  simp [catOrbit, Matrix2.orbit, Matrix2.act, cat]
  omega

theorem catOrbit_y_recurrence (v : Vector2) (n : Nat) :
    (catOrbit v (n + 2)).y = 3 * (catOrbit v (n + 1)).y - (catOrbit v n).y := by
  simp [catOrbit, Matrix2.orbit, Matrix2.act, cat]
  omega

end Paper5
