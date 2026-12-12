import ReversalMidpointSquares

namespace A059795Exhaustive

open ReversalMidpointSquares

def block : Nat := 100000000
def denominator15 : Nat := 1000000000000000
def denominator16 : Nat := 10000000000000000
def crossover16 : Nat := 3162277660168380

def squareDiv15 (a c : Nat) : Nat :=
  let p := a*c + c*a
  let q := p / 10000000
  let r := p % 10000000
  10*a*a + q + (r*100000000 + c*c) / denominator15

def squareDiv16 (a c : Nat) : Nat :=
  let p := a*c + c*a
  let q := p / block
  let r := p % block
  a*a + q + (r*block + c*c) / denominator16

theorem square_expand (a c : Nat) :
    (a*block+c)^2 = a*a*block*block + (a*c+c*a)*block + c*c := by
  dsimp [block]
  have hdouble : a*(c*100000000) + a*(c*100000000) = a*(c*200000000) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem square15 {a c : Nat} (hc : c < block) :
    (a*block+c)^2 / denominator15 = squareDiv15 a c := by
  dsimp [squareDiv15, denominator15, block]
  let p := a*c+c*a
  let q := p / 10000000
  let r := p % 10000000
  have hp : 10000000*q + r = p := by dsimp [q, r]; omega
  have hbase : 10000000 * 100000000 = 1000000000000000 := by decide
  have hbase2 : 100000000 * 100000000 = 10 * 1000000000000000 := by decide
  have hsq := square_expand a c
  dsimp [block] at hsq
  have h1 : a*a*100000000*100000000 = (10*a*a)*1000000000000000 := by
    rw [show a*a*100000000*100000000 = a*a*(100000000*100000000) by rw [Nat.mul_assoc], hbase2]
    calc
      a*a*(10*1000000000000000) = (a*a*10)*1000000000000000 := by
        exact (Nat.mul_assoc (a*a) 10 1000000000000000).symm
      _ = (10*a*a)*1000000000000000 := by
        congr 1
        calc
          a*a*10 = a*(a*10) := by rw [Nat.mul_assoc]
          _ = a*(10*a) := by rw [Nat.mul_comm a 10]
          _ = (a*10)*a := by exact (Nat.mul_assoc a 10 a).symm
          _ = (10*a)*a := by rw [Nat.mul_comm a 10]
  have h2 : (10000000*q+r)*100000000 = q*1000000000000000+r*100000000 := by
    calc
      (10000000*q+r)*100000000 =
          (10000000*q)*100000000 + r*100000000 := Nat.add_mul _ _ _
      _ = (q*10000000)*100000000 + r*100000000 := by
        rw [Nat.mul_comm 10000000 q]
      _ = q*(10000000*100000000) + r*100000000 := by
        rw [Nat.mul_assoc]
      _ = q*1000000000000000 + r*100000000 := by
        rw [hbase]
  have hsquare : (a*100000000+c)^2 =
      (10*a*a + q) * 1000000000000000 + (r*100000000+c*c) := by
    rw [hsq, show a*c+c*a = p by rfl, ← hp, h1, h2]
    omega
  rw [hsquare]
  rw [show (10*a*a+q)*1000000000000000 + (r*100000000+c*c) =
      (r*100000000+c*c) + (10*a*a+q)*1000000000000000 by omega]
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < (1000000000000000:Nat))]
  dsimp [p, q, r]
  omega

theorem square16 {a c : Nat} (hc : c < block) :
    (a*block+c)^2 / denominator16 = squareDiv16 a c := by
  dsimp [squareDiv16, denominator16, block]
  let p := a*c+c*a
  let q := p / 100000000
  let r := p % 100000000
  have hp : 100000000*q + r = p := by dsimp [q, r]; omega
  have hbase : 100000000 * 100000000 = 10 ^ 16 := by decide
  have hsq := square_expand a c
  dsimp [block] at hsq
  have h1 : a*a*100000000*100000000 = (a*a)*(10^16) := by
    rw [show a*a*100000000*100000000 = a*a*(100000000*100000000) by rw [Nat.mul_assoc], hbase]
  have h2 : (100000000*q+r)*100000000 = q*(10^16)+r*100000000 := by
    calc
      (100000000*q+r)*100000000 =
          (100000000*q)*100000000 + r*100000000 := Nat.add_mul _ _ _
      _ = (q*100000000)*100000000 + r*100000000 := by
        rw [Nat.mul_comm 100000000 q]
      _ = q*(100000000*100000000) + r*100000000 := by
        rw [Nat.mul_assoc]
      _ = q*(10^16) + r*100000000 := by
        rw [hbase]
  have hsquare : (a*100000000+c)^2 =
      (a*a + q) * (10 ^ 16) + (r*100000000+c*c) := by
    rw [hsq, show a*c+c*a = p by rfl, ← hp, h1, h2]
    omega
  rw [hsquare]
  rw [show (a*a+q)*(10^16) + (r*100000000+c*c) =
      (r*100000000+c*c) + (a*a+q)*(10^16) by omega]
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < (10 ^ 16 : Nat))]
  dsimp [p, q, r]
  omega

def squareQuotient15 (n : Nat) : Nat :=
  squareDiv15 (n / block) (n % block)

def squareQuotient16 (n : Nat) : Nat :=
  squareDiv16 (n / block) (n % block)

theorem squareQuotient15_eq (n : Nat) :
    n^2 / denominator15 = squareQuotient15 n := by
  have hdecomp : n = (n / block) * block + n % block := by
    calc
      n = block * (n / block) + n % block := (Nat.div_add_mod n block).symm
      _ = (n / block) * block + n % block := by rw [Nat.mul_comm]
  rw [hdecomp]
  have hq : ((n / block) * block + n % block) / block = n / block := by
    apply (div_eq_iff_half_open_cell (d := block) (a := n / block)
      (n := (n / block) * block + n % block) (by decide)).2
    have hr := Nat.mod_lt n (by decide : 0 < block)
    constructor
    · omega
    · rw [Nat.add_mul]
      omega
  simpa [squareQuotient15, hq] using square15 (a := n / block) (c := n % block)
    (Nat.mod_lt n (by decide))

theorem squareQuotient16_eq (n : Nat) :
    n^2 / denominator16 = squareQuotient16 n := by
  have hdecomp : n = (n / block) * block + n % block := by
    calc
      n = block * (n / block) + n % block := (Nat.div_add_mod n block).symm
      _ = (n / block) * block + n % block := by rw [Nat.mul_comm]
  rw [hdecomp]
  have hq : ((n / block) * block + n % block) / block = n / block := by
    apply (div_eq_iff_half_open_cell (d := block) (a := n / block)
      (n := (n / block) * block + n % block) (by decide)).2
    have hr := Nat.mod_lt n (by decide : 0 < block)
    constructor
    · omega
    · rw [Nat.add_mul]
      omega
  simpa [squareQuotient16, hq] using square16 (a := n / block) (c := n % block)
    (Nat.mod_lt n (by decide))

def candidateValue (a t : Nat) : Nat :=
  a * block + reverseFixed 10 8 t

def candidateHit15 (a lo hi t : Nat) : Bool :=
  let c := reverseFixed 10 8 t
  let n := a * block + c
  lo ≤ n && n ≤ hi && c % 10 != 0 &&
    squareDiv15 a c == t * block + reverseFixed 10 8 a

def candidateHit16 (a lo hi t : Nat) : Bool :=
  let c := reverseFixed 10 8 t
  let n := a * block + c
  lo ≤ n && n ≤ hi && c % 10 != 0 &&
    squareDiv16 a c == t * block + reverseFixed 10 8 a

def scanCandidates15 (a lo hi thi t : Nat) : Bool :=
  if thi < t then true
  else if candidateHit15 a lo hi t then false
  else scanCandidates15 a lo hi thi (t + 1)
termination_by thi + 1 - t

def scanCandidates16 (a lo hi thi t : Nat) : Bool :=
  if thi < t then true
  else if candidateHit16 a lo hi t then false
  else scanCandidates16 a lo hi thi (t + 1)
termination_by thi + 1 - t

def scanSegment15 (a lo hi : Nat) : Bool :=
  if hi < lo then true
  else
    let tlo := min (block - 1) (squareQuotient15 lo / block)
    let thi := min (block - 1) (squareQuotient15 hi / block)
    scanCandidates15 a lo hi thi tlo

def scanSegment16 (a lo hi : Nat) : Bool :=
  if hi < lo then true
  else
    let tlo := min (block - 1) (squareQuotient16 lo / block)
    let thi := min (block - 1) (squareQuotient16 hi / block)
    scanCandidates16 a lo hi thi tlo

def scanBlock (a : Nat) : Bool :=
  let lo := a * block
  let hi := (a + 1) * block - 1
  let first := if lo < crossover16 then
      scanSegment15 a lo (min hi (crossover16 - 1))
    else true
  let second := if hi ≥ crossover16 then
      scanSegment16 a (max lo crossover16) hi
    else true
  first && second

def scanHigh (a : Nat) : Bool :=
  if block ≤ a then true
  else scanBlock a && scanHigh (a + 1)
termination_by block - a

def scanHighUntil (last a : Nat) : Bool :=
  if last < a then true
  else scanBlock a && scanHighUntil last (a + 1)
termination_by last + 1 - a

def scan16 : Bool := scanHighUntil (block - 1) 10000000



open ReversalMidpointSquares

def length16Hit (n : Nat) : Prop :=
  1000000000000000 ≤ n ∧ n < 10000000000000000 ∧ n % 10 ≠ 0 ∧
    ((n < crossover16 ∧ n^2 / denominator15 = reverseFixed 10 16 n) ∨
      (crossover16 ≤ n ∧ n^2 / denominator16 = reverseFixed 10 16 n))

theorem block_decomposition (n : Nat) :
    n = (n / block) * block + n % block := by
  calc
    n = block * (n / block) + n % block := (Nat.div_add_mod n block).symm
    _ = (n / block) * block + n % block := by rw [Nat.mul_comm]

theorem block_reverse_decomposition {a c : Nat} (hc : c < block) :
    reverseFixed 10 16 (a * block + c) =
      reverseFixed 10 8 c * block + reverseFixed 10 8 a := by
  simpa [block, show 16 = 8 + 8 by decide] using
    (reverseFixed_block (b := 10) (low := 8) (high := 8) (a := a) (c := c)
      (by decide) (by simpa [block] using hc))

theorem square_quotient_monotone {d x y : Nat} (hd : 0 < d) (hxy : x ≤ y) :
    x^2 / d ≤ y^2 / d := by
  apply Nat.div_le_div_right
  simpa [Nat.pow_two] using Nat.mul_self_le_mul_self hxy

theorem hit_block_data {n : Nat} (h : length16Hit n) :
    let a := n / block
    let c := n % block
    let t := reverseFixed 10 8 c
    (10000000 ≤ a ∧ a < block ∧ c < block ∧
      ((n < crossover16 ∧
        squareQuotient15 n = t * block + reverseFixed 10 8 a) ∨
       (crossover16 ≤ n ∧
        squareQuotient16 n = t * block + reverseFixed 10 8 a))) := by
  dsimp
  have hc : n % block < block := Nat.mod_lt n (by decide)
  have hdecomp := block_decomposition n
  have ha_low : 10000000 ≤ n / block := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < block)).2
    rw [show 10000000 * block = 1000000000000000 by decide]
    exact h.1
  have ha_high : n / block < block := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < block)).2
    have hnhi := h.2.1
    rw [hdecomp] at hnhi
    rw [hdecomp]
    rw [show block * block = 10000000000000000 by decide]
    exact hnhi
  have hrev := block_reverse_decomposition (a := n / block) (c := n % block) hc
  have hrev' : reverseFixed 10 16 n =
      reverseFixed 10 8 (n % block) * block + reverseFixed 10 8 (n / block) := by
    calc
      reverseFixed 10 16 n =
          reverseFixed 10 16 ((n / block) * block + n % block) :=
        congrArg (reverseFixed 10 16) hdecomp
      _ = reverseFixed 10 8 (n % block) * block +
          reverseFixed 10 8 (n / block) := hrev
  have hdata := h.2.2.2
  refine ⟨ha_low, ha_high, hc, ?_⟩
  rcases hdata with hdata | hdata
  · left
    constructor
    · exact hdata.1
    · calc
        squareQuotient15 n = n^2 / denominator15 := (squareQuotient15_eq n).symm
        _ = reverseFixed 10 16 n := hdata.2
        _ = reverseFixed 10 8 (n % block) * block +
            reverseFixed 10 8 (n / block) := hrev'

  · right
    constructor
    · exact hdata.1
    · calc
        squareQuotient16 n = n^2 / denominator16 := (squareQuotient16_eq n).symm
        _ = reverseFixed 10 16 n := hdata.2
        _ = reverseFixed 10 8 (n % block) * block +
            reverseFixed 10 8 (n / block) := hrev'

theorem scanCandidates15_false_of_hit {a lo hi thi tlo t : Nat}
    (htlo : tlo ≤ t) (hthi : t ≤ thi)
    (hhit : candidateHit15 a lo hi t = true) :
    scanCandidates15 a lo hi thi tlo = false := by
  generalize hk : t - tlo = k
  induction k generalizing tlo with
  | zero =>
    have heq : tlo = t := by omega
    subst tlo
    simp [scanCandidates15, hthi, hhit]
  | succ k ih =>
    have hnot : ¬ thi < tlo := by omega
    rw [scanCandidates15]
    rw [if_neg hnot]
    by_cases hcurrent : candidateHit15 a lo hi tlo = true
    · simp [hcurrent]
    · have hnext : tlo + 1 ≤ t := by omega
      have hstep : t - (tlo + 1) = k := by omega
      have hrec := ih (tlo := tlo + 1) hnext hstep
      simpa [hcurrent] using hrec

theorem scanCandidates16_false_of_hit {a lo hi thi tlo t : Nat}
    (htlo : tlo ≤ t) (hthi : t ≤ thi)
    (hhit : candidateHit16 a lo hi t = true) :
    scanCandidates16 a lo hi thi tlo = false := by
  generalize hk : t - tlo = k
  induction k generalizing tlo with
  | zero =>
    have heq : tlo = t := by omega
    subst tlo
    simp [scanCandidates16, hthi, hhit]
  | succ k ih =>
    have hnot : ¬ thi < tlo := by omega
    rw [scanCandidates16]
    rw [if_neg hnot]
    by_cases hcurrent : candidateHit16 a lo hi tlo = true
    · simp [hcurrent]
    · have hnext : tlo + 1 ≤ t := by omega
      have hstep : t - (tlo + 1) = k := by omega
      have hrec := ih (tlo := tlo + 1) hnext hstep
      simpa [hcurrent] using hrec

theorem length16_hit15_candidate {n lo hi : Nat} (h : length16Hit n)
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hhi_cross : hi < crossover16) :
    let a := n / block
    let c := n % block
    let t := reverseFixed 10 8 c
    (min (block - 1) (squareQuotient15 lo / block) ≤ t ∧
      t ≤ min (block - 1) (squareQuotient15 hi / block) ∧
      candidateHit15 a lo hi t = true) := by
  dsimp
  let a := n / block
  let c := n % block
  let t := reverseFixed 10 8 c
  have hd := hit_block_data h
  dsimp at hd
  rcases hd with ⟨ha_low, ha_high, hc, hbranches⟩
  have hn_cross : n < crossover16 := by omega
  have hqeq : squareQuotient15 n = t * block + reverseFixed 10 8 a := by
    have hbranch : n < crossover16 ∧
        squareQuotient15 n = reverseFixed 10 8 (n % block) * block +
          reverseFixed 10 8 (n / block) := by
      rcases hbranches with hbranch | hbranch
      · exact hbranch
      · omega
    simpa [a, t] using hbranch.2
  have hsqlo : squareQuotient15 lo ≤ squareQuotient15 n := by
    rw [← squareQuotient15_eq lo, ← squareQuotient15_eq n]
    exact square_quotient_monotone (by decide) hlo
  have hsqhi : squareQuotient15 n ≤ squareQuotient15 hi := by
    rw [← squareQuotient15_eq n, ← squareQuotient15_eq hi]
    exact square_quotient_monotone (by decide) hhi
  have ht_lt : t < block := by
    dsimp [t, c]
    exact reverseFixed_lt_pow (by decide) hc
  have hs_lt : reverseFixed 10 8 a < block := by
    dsimp [a]
    exact reverseFixed_lt_pow (by decide) ha_high
  have hqdiv : squareQuotient15 n / block = t := by
    rw [hqeq]
    apply (div_eq_iff_half_open_cell (d := block) (a := t)
      (n := t * block + reverseFixed 10 8 a) (by decide)).2
    constructor
    · omega
    · rw [Nat.add_mul]
      omega
  have ht_lower : squareQuotient15 lo / block ≤ t := by
    calc
      squareQuotient15 lo / block ≤ squareQuotient15 n / block :=
        Nat.div_le_div_right hsqlo
      _ = t := hqdiv
  have ht_upper : t ≤ squareQuotient15 hi / block := by
    calc
      t = squareQuotient15 n / block := hqdiv.symm
      _ ≤ squareQuotient15 hi / block := Nat.div_le_div_right hsqhi
  have htlo : min (block - 1) (squareQuotient15 lo / block) ≤ t :=
    Nat.le_trans (Nat.min_le_right _ _) ht_lower
  have hthi : t ≤ min (block - 1) (squareQuotient15 hi / block) :=
    (Nat.le_min).2 ⟨Nat.le_sub_one_of_lt ht_lt, ht_upper⟩
  have hrevrev : reverseFixed 10 8 (reverseFixed 10 8 c) = c :=
    reverseFixed_involutive (by decide) hc
  have hn_candidate : a * block + reverseFixed 10 8 t = n := by
    calc
      a * block + reverseFixed 10 8 t = a * block + c := by
        rw [show t = reverseFixed 10 8 c by rfl, hrevrev]
      _ = n := by
        dsimp [a, c]
        exact (block_decomposition n).symm
  have hterm : c % 10 ≠ 0 := by
    intro hzero
    apply h.2.2.1
    have hmod : n % 10 = c % 10 := by
      have hmod' := congrArg (fun x : Nat => x % 10) (block_decomposition n)
      simpa [a, c, block, Nat.add_mod] using hmod'
    rw [hmod, hzero]
  have hcanq : squareDiv15 a c = t * block + reverseFixed 10 8 a := by
    simpa [squareQuotient15, a, c] using hqeq
  have hrev_t : reverseFixed 10 8 t = c := by
    simpa [t] using hrevrev
  have hn_candidate' : n / block * block + c = n := by
    simpa [c] using (block_decomposition n).symm
  have hcanq' : squareDiv15 (n / block) c =
      reverseFixed 10 8 (n % block) * block + reverseFixed 10 8 (n / block) := by
    simpa [a, c, t] using hcanq
  refine ⟨htlo, hthi, ?_⟩
  dsimp [candidateHit15]
  rw [hrev_t, hn_candidate', hcanq']
  simp [hterm, hlo, hhi]

theorem length16_hit16_candidate {n lo hi : Nat} (h : length16Hit n)
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hlo_cross : crossover16 ≤ lo) :
    let a := n / block
    let c := n % block
    let t := reverseFixed 10 8 c
    (min (block - 1) (squareQuotient16 lo / block) ≤ t ∧
      t ≤ min (block - 1) (squareQuotient16 hi / block) ∧
      candidateHit16 a lo hi t = true) := by
  dsimp
  let a := n / block
  let c := n % block
  let t := reverseFixed 10 8 c
  have hd := hit_block_data h
  dsimp at hd
  rcases hd with ⟨ha_low, ha_high, hc, hbranches⟩
  have hn_cross : crossover16 ≤ n := by omega
  have hqeq : squareQuotient16 n = t * block + reverseFixed 10 8 a := by
    have hbranch : crossover16 ≤ n ∧
        squareQuotient16 n = reverseFixed 10 8 (n % block) * block +
          reverseFixed 10 8 (n / block) := by
      rcases hbranches with hbranch | hbranch
      · omega
      · exact hbranch
    simpa [a, t] using hbranch.2
  have hsqlo : squareQuotient16 lo ≤ squareQuotient16 n := by
    rw [← squareQuotient16_eq lo, ← squareQuotient16_eq n]
    exact square_quotient_monotone (by decide) hlo
  have hsqhi : squareQuotient16 n ≤ squareQuotient16 hi := by
    rw [← squareQuotient16_eq n, ← squareQuotient16_eq hi]
    exact square_quotient_monotone (by decide) hhi
  have ht_lt : t < block := by
    dsimp [t, c]
    exact reverseFixed_lt_pow (by decide) hc
  have hs_lt : reverseFixed 10 8 a < block := by
    dsimp [a]
    exact reverseFixed_lt_pow (by decide) ha_high
  have hqdiv : squareQuotient16 n / block = t := by
    rw [hqeq]
    apply (div_eq_iff_half_open_cell (d := block) (a := t)
      (n := t * block + reverseFixed 10 8 a) (by decide)).2
    constructor
    · omega
    · rw [Nat.add_mul]
      omega
  have ht_lower : squareQuotient16 lo / block ≤ t := by
    calc
      squareQuotient16 lo / block ≤ squareQuotient16 n / block :=
        Nat.div_le_div_right hsqlo
      _ = t := hqdiv
  have ht_upper : t ≤ squareQuotient16 hi / block := by
    calc
      t = squareQuotient16 n / block := hqdiv.symm
      _ ≤ squareQuotient16 hi / block := Nat.div_le_div_right hsqhi
  have htlo : min (block - 1) (squareQuotient16 lo / block) ≤ t :=
    Nat.le_trans (Nat.min_le_right _ _) ht_lower
  have hthi : t ≤ min (block - 1) (squareQuotient16 hi / block) :=
    (Nat.le_min).2 ⟨Nat.le_sub_one_of_lt ht_lt, ht_upper⟩
  have hrevrev : reverseFixed 10 8 (reverseFixed 10 8 c) = c :=
    reverseFixed_involutive (by decide) hc
  have hn_candidate : a * block + reverseFixed 10 8 t = n := by
    calc
      a * block + reverseFixed 10 8 t = a * block + c := by
        rw [show t = reverseFixed 10 8 c by rfl, hrevrev]
      _ = n := by
        dsimp [a, c]
        exact (block_decomposition n).symm
  have hterm : c % 10 ≠ 0 := by
    intro hzero
    apply h.2.2.1
    have hmod : n % 10 = c % 10 := by
      have hmod' := congrArg (fun x : Nat => x % 10) (block_decomposition n)
      simpa [a, c, block, Nat.add_mod] using hmod'
    rw [hmod, hzero]
  have hcanq : squareDiv16 a c = t * block + reverseFixed 10 8 a := by
    simpa [squareQuotient16, a, c] using hqeq
  have hrev_t : reverseFixed 10 8 t = c := by
    simpa [t] using hrevrev
  have hn_candidate' : n / block * block + c = n := by
    simpa [c] using (block_decomposition n).symm
  have hcanq' : squareDiv16 (n / block) c =
      reverseFixed 10 8 (n % block) * block + reverseFixed 10 8 (n / block) := by
    simpa [a, c, t] using hcanq
  refine ⟨htlo, hthi, ?_⟩
  dsimp [candidateHit16]
  rw [hrev_t, hn_candidate', hcanq']
  simp [hterm, hlo, hhi]

theorem scanSegment15_false_of_hit {n lo hi : Nat} (h : length16Hit n)
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hhi_cross : hi < crossover16) :
    scanSegment15 (n / block) lo hi = false := by
  have hcand := length16_hit15_candidate h hlo hhi hhi_cross
  rw [scanSegment15]
  rw [if_neg (by omega : ¬ hi < lo)]
  exact scanCandidates15_false_of_hit hcand.1 hcand.2.1 hcand.2.2

theorem scanSegment16_false_of_hit {n lo hi : Nat} (h : length16Hit n)
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hlo_cross : crossover16 ≤ lo) :
    scanSegment16 (n / block) lo hi = false := by
  have hcand := length16_hit16_candidate h hlo hhi hlo_cross
  rw [scanSegment16]
  rw [if_neg (by omega : ¬ hi < lo)]
  exact scanCandidates16_false_of_hit hcand.1 hcand.2.1 hcand.2.2

theorem length16_block_bounds {n : Nat} (h : length16Hit n) :
    let a := n / block
    (a * block ≤ n ∧ n ≤ (a + 1) * block - 1) := by
  dsimp
  have hc : n % block < block := Nat.mod_lt n (by decide)
  have hdecomp := block_decomposition n
  constructor
  · omega
  · have hlt : n < (n / block + 1) * block := by
      calc
        n = n / block * block + n % block := hdecomp
        _ < (n / block + 1) * block := by
          rw [Nat.add_mul]
          omega
    exact Nat.le_sub_one_of_lt hlt

theorem scanBlock_false_of_hit {n : Nat} (h : length16Hit n) :
    scanBlock (n / block) = false := by
  have hb := length16_block_bounds h
  dsimp at hb
  rcases hb with ⟨hblo, hbhi⟩
  rcases h.2.2.2 with hleft | hright
  · have hseg_lo : n / block * block ≤ n := hblo
    have hseg_upper : n ≤ min ((n / block + 1) * block - 1) (crossover16 - 1) := by
      exact (Nat.le_min).2 ⟨hbhi, Nat.le_sub_one_of_lt hleft.1⟩
    have hfalse := scanSegment15_false_of_hit h hseg_lo hseg_upper (by
      exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega))
    have hblock_low_cross : n / block * block < crossover16 := by omega
    dsimp [scanBlock]
    simp [hblock_low_cross, hfalse]
  · have hseg_lo : max (n / block * block) crossover16 ≤ n := by
      exact (Nat.max_le).2 ⟨hblo, hright.1⟩
    have hseg_hi : n ≤ (n / block + 1) * block - 1 := hbhi
    have hfalse := scanSegment16_false_of_hit h hseg_lo hseg_hi
      (Nat.le_max_right _ _)
    have hblock_hi_cross : crossover16 ≤ (n / block + 1) * block - 1 := by omega
    dsimp [scanBlock]
    simp [hblock_hi_cross, hfalse]

theorem scanHigh_succ_of_true {a : Nat} (ha : a < block)
    (h : scanHigh a = true) : scanHigh (a + 1) = true := by
  rw [scanHigh] at h
  rw [if_neg (by omega : ¬ block ≤ a)] at h
  exact (Bool.and_eq_true _ _).mp h |>.2

theorem scanHigh_at_of_true {start a : Nat} (hstart : start ≤ a)
    (ha : a < block) (h : scanHigh start = true) : scanHigh a = true := by
  generalize hk : a - start = k
  induction k generalizing start with
  | zero =>
    have heq : start = a := by omega
    simpa [heq] using h
  | succ k ih =>
    have hlt : start < a := by omega
    have hnext : scanHigh (start + 1) = true :=
      scanHigh_succ_of_true (by omega) h
    have hstep : a - (start + 1) = k := by omega
    exact ih (start := start + 1) (by omega) hnext hstep

theorem scanHighUntil_succ_of_true {last a : Nat} (ha : a ≤ last)
    (h : scanHighUntil last a = true) : scanHighUntil last (a + 1) = true := by
  rw [scanHighUntil] at h
  rw [if_neg (by omega : ¬ last < a)] at h
  exact (Bool.and_eq_true _ _).mp h |>.2

theorem scanHighUntil_at_of_true {last start a : Nat} (hstart : start ≤ a)
    (ha : a ≤ last) (h : scanHighUntil last start = true) :
    scanHighUntil last a = true := by
  generalize hk : a - start = k
  induction k generalizing start with
  | zero =>
    have heq : start = a := by omega
    simpa [heq] using h
  | succ k ih =>
    have hlt : start < a := by omega
    have hnext : scanHighUntil last (start + 1) = true :=
      scanHighUntil_succ_of_true (by omega) h
    have hstep : a - (start + 1) = k := by omega
    exact ih (start := start + 1) (by omega) hnext hstep

theorem length16_no_hit_of_scan (hscan : scan16 = true) {n : Nat}
    (h : length16Hit n) : False := by
  have hd := hit_block_data h
  dsimp at hd
  have ha_low : 10000000 ≤ n / block := hd.1
  have ha_high : n / block < block := hd.2.1
  have hhigh : scanHighUntil (block - 1) (n / block) = true :=
    scanHighUntil_at_of_true ha_low (by omega) hscan
  rw [scanHighUntil] at hhigh
  rw [if_neg (by omega : ¬ block - 1 < n / block)] at hhigh
  have hblock : scanBlock (n / block) = true := (Bool.and_eq_true _ _).mp hhigh |>.1
  have hblock_false := scanBlock_false_of_hit h
  rw [hblock_false] at hblock
  cases hblock


end A059795Exhaustive
