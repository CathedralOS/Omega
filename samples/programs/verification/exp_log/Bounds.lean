import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace FixedExp

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

-- Enclose the constant used by both pieces of the reduction.
theorem log_two :
    693147180559945309417232121 / 10^27 ≤ Real.log 2 ∧
    Real.log 2 ≤ 693147180559945309417232122 / 10^27 := by
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    have bound := Real.exp_bound' (x := 693147180559945309417232121 / 10^27)
      (by norm_num) (by norm_num) (n := 29) (by decide)
    exact bound.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    have bound := Real.exp_bound (x := 693147180559945309417232122 / 10^27)
      (by norm_num) (n := 29) (by decide)
    have lower := (abs_le.mp bound).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at lower
    linarith only [lower]

def scaled (fraction order : ℕ) : ℕ → ℕ
  | 0 => 10^18
  | count + 1 => 10^18 + scaled fraction (order+1) count * fraction / 10^18 / order

noncomputable def ideal (argument : ℝ) (order : ℕ) : ℕ → ℝ
  | 0 => 1
  | count + 1 => 1 + ideal argument (order+1) count * argument / order

theorem floor_error (fraction : ℕ) (hf : fraction ≤ 700000000000000000)
    (count order : ℕ) (ho : 0 < order) :
    |ideal (fraction / 10^18) order count * 10^18 - scaled fraction order count| ≤ 4 := by
  induction count generalizing order with
  | zero => norm_num [ideal, scaled]
  | succ count ih =>
    specialize ih (order+1) (by omega)
    let previous := scaled fraction (order+1) count
    have bound : (fraction : ℝ) / 10^18 ≤ 7/10 := by
      have hf' : (fraction : ℝ) ≤ 700000000000000000 := by exact_mod_cast hf
      linarith
    have err := mul_le_mul ih bound (by positivity) (by norm_num)
    rw [← abs_of_nonneg (show 0 ≤ (fraction : ℝ) / 10^18 by positivity), ← abs_mul] at err
    rw [abs_of_nonneg (show 0 ≤ (fraction : ℝ) / 10^18 by positivity)] at err
    have whole := Nat.div_add_mod (previous * fraction) (10^18 * order)
    have remBound := Nat.mod_lt (previous * fraction) (show 0 < 10^18 * order by positivity)
    have eq := congrArg (Nat.cast : ℕ → ℝ) whole
    have lt : (((previous * fraction) % (10^18 * order) : ℕ) : ℝ) <
        ((10^18 * order : ℕ) : ℝ) := by exact_mod_cast remBound
    have nonneg := Nat.cast_nonneg (α := ℝ) ((previous * fraction) % (10^18 * order))
    have pos : (1 : ℝ) ≤ order := by exact_mod_cast ho
    simp only [ideal, scaled, Nat.div_div_eq_div_mul]
    dsimp [previous] at eq lt nonneg
    push_cast at eq lt ⊢
    obtain ⟨low, high⟩ := abs_le.mp err
    rw [abs_le]
    constructor <;> field_simp <;> linarith only [eq, lt, nonneg, pos, low, high]

theorem polynomial (argument : ℝ) :
    ideal argument 1 20 =
      ∑ index ∈ Finset.range 21, argument ^ index / (index.factorial : ℝ) := by
  norm_num [ideal, Finset.sum_range_succ, Nat.factorial]
  ring


theorem local_error (fraction : ℕ) (hf : fraction ≤ 700000000000000000)
    (argument : ℝ) (close : |argument * 10^18 - fraction| ≤ 20) :
    |Real.exp argument * 10^18 - scaled fraction 1 20| ≤ 128 := by
  let reduced : ℝ := fraction / 10^18
  have hf' : (fraction : ℝ) ≤ 700000000000000000 := by exact_mod_cast hf
  have positive : 0 ≤ reduced := by unfold reduced; positivity
  have small : reduced ≤ 1 := by unfold reduced; linarith
  have tiny : |argument - reduced| ≤ 20/10^18 := by
    unfold reduced
    rw [abs_le] at close ⊢
    constructor <;> linarith
  have change := Real.abs_exp_sub_one_le (tiny.trans (by norm_num))
  have size : |Real.exp reduced| ≤ 3 := by
    rw [abs_of_pos (Real.exp_pos _)]
    have bound := Real.exp_bound' positive small (n := 1) (by decide)
    simp at bound
    linarith
  have transfer : |Real.exp argument - Real.exp reduced| ≤ 120/10^18 := by
    have delta := mul_le_mul size (change.trans
      (mul_le_mul_of_nonneg_left tiny (by norm_num))) (abs_nonneg _) (by norm_num)
    rw [← abs_mul, mul_sub, ← Real.exp_add, add_sub_cancel, mul_one] at delta
    exact delta.trans (by norm_num)
  have rangeBound : |reduced| ≤ 1 := by rwa [abs_of_nonneg positive]
  have tail := Real.exp_bound rangeBound (n := 21) (by decide)
  rw [← polynomial] at tail
  have truncation : |Real.exp reduced - ideal reduced 1 20| ≤ 1/10^18 := by
    refine tail.trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) rangeBound)
      (by positivity))
    norm_num [Nat.factorial]
  have rounded : |ideal reduced 1 20 * 10^18 - scaled fraction 1 20| ≤ 4 :=
    floor_error fraction hf 20 1 (by decide)
  rw [abs_le] at transfer truncation rounded ⊢
  constructor <;> linarith

def whole (magnitude : ℕ) := magnitude / 693147181
def reduced (magnitude : ℕ) :=
  magnitude % 693147181 * 1000000000 + whole magnitude * 440054690 +
    whole magnitude * 582767878 / 1000000000
def extra (magnitude : ℕ) := reduced magnitude / 693147180559945309
def remainder (magnitude : ℕ) := reduced magnitude % 693147180559945309

theorem reduction (magnitude : ℕ) (hm : magnitude ≤ 9223372036854775808) :
    |((magnitude : ℝ) / 10^9 - ((whole magnitude : ℝ) + extra magnitude) *
        Real.log 2) * 10^18 - remainder magnitude| ≤ 19 := by
  have first : whole magnitude ≤ 14000000000 := by unfold whole; omega
  have second : extra magnitude ≤ 10 := by unfold extra reduced; omega
  have residual : remainder magnitude + 693147180559945309 * extra magnitude +
      693147180559945310 * whole magnitude =
      magnitude * 1000000000 + whole magnitude * 582767878 / 1000000000 := by
    unfold remainder extra reduced whole
    omega
  have wholeBound : (whole magnitude : ℝ) ≤ 14000000000 := by exact_mod_cast first
  have extraBound : (extra magnitude : ℝ) ≤ 10 := by exact_mod_cast second
  have split := congrArg (Nat.cast : ℕ → ℝ) residual
  have correction := congrArg (Nat.cast : ℕ → ℝ)
    (Nat.div_add_mod (whole magnitude * 582767878) 1000000000)
  have low : 0 ≤ (((whole magnitude * 582767878) % 1000000000 : ℕ) : ℝ) := by positivity
  have high : (((whole magnitude * 582767878) % 1000000000 : ℕ) : ℝ) < 1000000000 := by
    exact_mod_cast Nat.mod_lt (whole magnitude * 582767878) (by decide : 0 < 1000000000)
  push_cast at split correction
  have sign : 0 ≤ (whole magnitude : ℝ) + extra magnitude := by positivity
  have left := mul_le_mul_of_nonneg_left log_two.1 sign
  have right := mul_le_mul_of_nonneg_left log_two.2 sign
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (whole magnitude),
    Nat.cast_nonneg (α := ℝ) (extra magnitude)]


def power (magnitude : ℕ) (negative : Bool) : ℤ :=
  let count : ℤ := (whole magnitude : ℤ) + extra magnitude
  if negative then -count - 1 else count

def fraction (magnitude : ℕ) (negative : Bool) :=
  if negative then 693147180559945309 - remainder magnitude else remainder magnitude

noncomputable def argument (magnitude : ℕ) (negative : Bool) : ℝ :=
  if negative then -(magnitude : ℝ) / 10^9 else magnitude / 10^9

-- This includes both i64 endpoints. The magnitude of the negative endpoint
-- is computed in unsigned arithmetic by the Omega implementation.
theorem accurate (magnitude : ℕ) (negative : Bool) (hm : magnitude ≤ 9223372036854775808) :
    |Real.exp (argument magnitude negative) / (2 : ℝ) ^ power magnitude negative * 10^18 -
      scaled (fraction magnitude negative) 1 20| ≤ 128 := by
  have positive : 0 < (2 : ℝ) ^ power magnitude negative := by positivity
  rw [← Real.exp_log positive, Real.log_zpow, ← Real.exp_sub]
  have small : remainder magnitude < 693147180559945309 := by
    unfold remainder
    exact Nat.mod_lt _ (by decide)
  apply local_error
  · cases negative <;> simp [fraction] <;> omega
  have near := reduction magnitude hm
  cases negative
  · simpa [fraction, argument, power] using near.trans (by norm_num : (19 : ℝ) ≤ 20)
  · simp only [argument, power, fraction, ite_true]
    rw [Nat.cast_sub (by omega : remainder magnitude ≤ 693147180559945309)]
    push_cast
    rw [abs_le] at near ⊢
    constructor <;> linarith [log_two.1, log_two.2]

#print axioms accurate
end FixedExp

namespace FixedLog

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def unit : ℕ := 1000000000000000000
def ratio (value : ℕ) := min 500000000000000000 ((value - unit) * unit / (value + unit))
def square (value : ℕ) := ratio value * ratio value / unit
def terms (value order : ℕ) : ℕ → ℕ
  | 0 => 0
  | count + 1 => unit / order + terms value (order + 2) count * square value / unit

def series (value : ℕ) := terms value 1 20 * ratio value / unit / 500

noncomputable def exact (argument : ℝ) (order : ℕ) : ℕ → ℝ
  | 0 => 0
  | count + 1 => 1 / order + exact argument (order + 2) count * argument ^ 2

theorem floor_bounds (top bottom : ℕ) (positive : 0 < bottom) :
    0 ≤ (top : ℝ) / bottom - (top / bottom : ℕ) ∧
    (top : ℝ) / bottom - (top / bottom : ℕ) ≤ 1 := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) (Nat.div_add_mod top bottom)
  have bound : ((top % bottom : ℕ) : ℝ) < bottom := by exact_mod_cast Nat.mod_lt top positive
  push_cast at eq
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) (top % bottom)]

theorem unit_cast : (unit : ℝ) = 10^18 := by norm_num [unit]

theorem terms_error (value : ℕ) (argument : ℝ) (hp : 0 ≤ argument) (hb : argument ≤ 1/3)
    (hs : 0 ≤ argument ^ 2 * 10^18 - square value ∧
          argument ^ 2 * 10^18 - square value ≤ 2)
    (count order : ℕ) (ho : 0 < order) :
    exact argument order count ≤ 2 ∧
    0 ≤ exact argument order count * 10^18 - terms value order count ∧
    exact argument order count * 10^18 - terms value order count ≤ 10 := by
  induction count generalizing order with
  | zero => norm_num [terms, exact]
  | succ count ih =>
    obtain ⟨size, lower, upper⟩ := ih (order+2) (by omega)
    have bound : argument ^ 2 ≤ 1 / 9 := by
      exact (pow_le_pow_left₀ hp hb 2).trans (by norm_num)
    have base := floor_bounds unit order ho
    have product := floor_bounds (terms value (order+2) count * square value) unit (by decide)
    push_cast at product
    rw [unit_cast] at base product
    rw [show (10:ℝ)^18 / (order:ℝ) = 1 / (order:ℝ) * 10^18 by ring] at base
    have one : 1 / (order : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simpa using (show (1 : ℝ) ≤ order by exact_mod_cast ho)
    have factor := Nat.cast_nonneg (α := ℝ) (terms value (order+2) count)
    have maximum : (terms value (order+2) count : ℝ) ≤ 2 * 10^18 := by linarith
    have gap := mul_le_mul upper bound (sq_nonneg argument) (by norm_num)
    have gap0 := mul_nonneg lower (sq_nonneg argument)
    have loss := mul_le_mul maximum hs.2 hs.1 (by norm_num)
    have loss0 := mul_nonneg factor hs.1
    have termBound := mul_le_mul size bound (sq_nonneg argument) (by norm_num)
    simp only [exact, terms, Nat.cast_add]
    refine ⟨by linarith, ?_, ?_⟩ <;> linarith

theorem identify (argument : ℝ) :
    exact argument 1 20 * argument =
      ∑ index ∈ Finset.range 20, argument ^ (2*index+1) / (2*(index:ℝ)+1) := by
  norm_num [exact, Finset.sum_range_succ]
  ring

theorem series_error (value : ℕ) (lo : unit ≤ value) (hi : value < 2*unit) :
    |Real.log ((value:ℝ)/10^18)*10^15 - series value| ≤ 2 := by
  let argument : ℝ := ((value:ℝ)-10^18)/(value+10^18)
  have low : (10:ℝ)^18 ≤ value := by rw [← unit_cast]; exact_mod_cast lo
  have high : (value:ℝ) < 2*10^18 := by rw [← unit_cast]; exact_mod_cast hi
  have hp : 0 ≤ argument := div_nonneg (by linarith) (by positivity)
  have hb : argument ≤ 1/3 := by unfold argument; field_simp; linarith
  have hr := floor_bounds ((value-unit)*unit) (value+unit) (by unfold unit; omega)
  simp only [Nat.cast_mul, Nat.cast_sub lo, Nat.cast_add, unit_cast] at hr
  rw [show ((value:ℝ)-10^18)*10^18/(value+10^18) = argument*10^18 by unfold argument; ring] at hr
  have unclamped : (value - unit) * unit / (value + unit) ≤ 500000000000000000 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by unfold unit; omega)]
    unfold unit at *
    omega
  rw [← min_eq_right unclamped] at hr
  change 0 ≤ argument*10^18 - ratio value ∧ argument*10^18 - ratio value ≤ 1 at hr
  have hs : 0 ≤ argument ^ 2 * 10^18 - square value ∧
          argument ^ 2 * 10^18 - square value ≤ 2 := by
    have hf := floor_bounds (ratio value * ratio value) unit (by decide)
    push_cast at hf
    rw [unit_cast] at hf
    have bound : argument*10^18+ratio value ≤ 10^18 := by linarith
    have loss := mul_le_mul hr.2 bound (by positivity) (by norm_num)
    have loss0 := mul_nonneg hr.1 (show 0 ≤ argument*10^18+ratio value by positivity)
    unfold square
    constructor <;> linarith
  obtain ⟨size, lower, upper⟩ := terms_error value argument hp hb hs 20 1 (by decide)
  have gap := mul_le_mul upper hb hp (by norm_num)
  have gap0 := mul_nonneg lower hp
  have maximum : (terms value 1 20 : ℝ) ≤ 2 * 10^18 := by linarith
  have loss := mul_le_mul maximum hr.2 hr.1 (by norm_num)
  have loss0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (terms value 1 20)) hr.1
  have product := floor_bounds (terms value 1 20 * ratio value) unit (by decide)
  have final := floor_bounds (terms value 1 20 * ratio value / unit) 500 (by decide)
  push_cast at product final
  rw [unit_cast] at product
  have small : argument < 1 := by linarith
  have below := Real.sum_range_le_log_div hp small 20
  have above := Real.log_div_le_sum_range_add hp small 20
  have identity : (1+argument)/(1-argument) = (value:ℝ)/10^18 := by
    rw [div_eq_iff (by linarith : 1-argument ≠ 0)]
    unfold argument
    field_simp
    ring
  rw [← identify, identity] at below above
  have tail : argument^(2*20+1)/(1-argument^2) ≤ 1/10^18 := by
    have sq := pow_le_pow_left₀ hp hb 2
    rw [div_le_iff₀ (by linarith)]
    linarith [pow_le_pow_left₀ hp hb 41]
  rw [abs_le]
  unfold series
  constructor <;> linarith only [gap, gap0, loss, loss0, product.1, product.2, final.1,
    final.2, below, above, tail]


noncomputable def target (value : ℕ) : ℝ := Real.log ((value:ℝ)/10^18)*10^15

theorem shift (value power : ℕ) (positive : 0 < value) :
    target (value * 2^power) = target value + power * Real.log 2 * 10^15 := by
  unfold target
  push_cast
  rw [show (value:ℝ)*2^power/10^18 = value/10^18*2^power by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  ring

def lift0 (value : ℕ) : ℤ := series value

theorem lift0_error (value : ℕ) (lo : 1000000000000000000 ≤ value)
    (hi : value < 2000000000000000000) : |target value - lift0 value| ≤ 2 := by
  simpa [target, lift0] using series_error value lo hi

def lift1 (value : ℕ) : ℤ :=
  if value < 1000000000000000000 then lift0 (value * 2^1) - 693147180559945 else lift0 value

theorem lift1_error (value : ℕ) (lo : 500000000000000000 ≤ value)
    (hi : value < 2000000000000000000) : |target value - lift1 value| ≤ 3 := by
  unfold lift1
  split
  · have bound := lift0_error (value * 2^1) (by omega) (by omega)
    rw [shift value 1 (by omega), abs_le] at bound
    rw [abs_le]
    push_cast at bound ⊢
    constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]
  · exact (lift0_error value (by omega) hi).trans (by norm_num)

def lift2 (value : ℕ) : ℤ :=
  if value < 500000000000000000 then lift1 (value * 2^2) - 1386294361119891 else lift1 value

theorem lift2_error (value : ℕ) (lo : 125000000000000000 ≤ value)
    (hi : value < 2000000000000000000) : |target value - lift2 value| ≤ 4 := by
  unfold lift2
  split
  · have bound := lift1_error (value * 2^2) (by omega) (by omega)
    rw [shift value 2 (by omega), abs_le] at bound
    rw [abs_le]
    push_cast at bound ⊢
    constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]
  · exact (lift1_error value (by omega) hi).trans (by norm_num)

def lift4 (value : ℕ) : ℤ :=
  if value < 125000000000000000 then lift2 (value * 2^4) - 2772588722239781 else lift2 value

theorem lift4_error (value : ℕ) (lo : 7812500000000000 ≤ value)
    (hi : value < 2000000000000000000) : |target value - lift4 value| ≤ 5 := by
  unfold lift4
  split
  · have bound := lift2_error (value * 2^4) (by omega) (by omega)
    rw [shift value 4 (by omega), abs_le] at bound
    rw [abs_le]
    push_cast at bound ⊢
    constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]
  · exact (lift2_error value (by omega) hi).trans (by norm_num)

def lift8 (value : ℕ) : ℤ :=
  if value < 7812500000000000 then lift4 (value * 2^8) - 5545177444479562 else lift4 value

theorem lift8_error (value : ℕ) (lo : 30517578125000 ≤ value)
    (hi : value < 2000000000000000000) : |target value - lift8 value| ≤ 6 := by
  unfold lift8
  split
  · have bound := lift4_error (value * 2^8) (by omega) (by omega)
    rw [shift value 8 (by omega), abs_le] at bound
    rw [abs_le]
    push_cast at bound ⊢
    constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]
  · exact (lift4_error value (by omega) hi).trans (by norm_num)

def lift16 (value : ℕ) : ℤ :=
  if value < 30517578125000 then lift8 (value * 2^16) - 11090354888959125 else lift8 value

theorem lift16_error (value : ℕ) (lo : 465661288 ≤ value)
    (hi : value < 2000000000000000000) : |target value - lift16 value| ≤ 7 := by
  unfold lift16
  split
  · have bound := lift8_error (value * 2^16) (by omega) (by omega)
    rw [shift value 16 (by omega), abs_le] at bound
    rw [abs_le]
    push_cast at bound ⊢
    constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]
  · exact (lift8_error value (by omega) hi).trans (by norm_num)

def lift32 (value : ℕ) : ℤ :=
  if value < 465661288 then lift16 (value * 2^32) - 22180709777918250 else lift16 value

theorem lift32_error (value : ℕ) (lo : 1 ≤ value)
    (hi : value < 2000000000000000000) : |target value - lift32 value| ≤ 8 := by
  unfold lift32
  split
  · have bound := lift16_error (value * 2^32) (by omega) (by omega)
    rw [shift value 32 (by omega), abs_le] at bound
    rw [abs_le]
    push_cast at bound ⊢
    constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]
  · exact (lift16_error value (by omega) hi).trans (by norm_num)

theorem discard (value base : ℕ) (lo : 1000000000000000000 ≤ base)
    (below : base ≤ value) (above : value ≤ base + 16) :
    |target value - target base| ≤ 1 := by
  have low : (1000000000000000000:ℝ) ≤ base := by exact_mod_cast lo
  have hb : (0:ℝ) < base := by linarith
  have hv : (0:ℝ) < value := by exact_mod_cast (show 0 < value by omega)
  have minimum : (1:ℝ) ≤ value / (base:ℝ) := by
    rw [one_le_div hb]
    exact_mod_cast below
  have maximum : (value:ℝ) / base ≤ 1 + 16/10^18 := by
    rw [div_le_iff₀ hb]
    linarith [show (value:ℝ) ≤ base+16 by exact_mod_cast above]
  unfold target
  rw [Real.log_div hv.ne' (by norm_num), Real.log_div hb.ne' (by norm_num)]
  have lower := Real.log_nonneg minimum
  have upper := Real.log_le_sub_one_of_pos (by positivity : 0 < (value:ℝ)/base)
  rw [Real.log_div hv.ne' hb.ne'] at lower upper
  rw [abs_le]
  constructor <;> linarith

theorem down (value power : ℕ) (lo : 1000000000000000000 ≤ value / 2^power)
    (hi : value / 2^power < 2000000000000000000) (small : 2^power ≤ 16) :
    |target value - ((series (value / 2^power):ℝ) + power * Real.log 2 * 10^15)| ≤ 3 := by
  let reduced := value / 2^power
  have bound : |target reduced - series reduced| ≤ 2 := series_error reduced lo hi
  have positive : 0 < 2^power := by positivity
  have base : 1000000000000000000 ≤ reduced*2^power :=
    lo.trans (Nat.le_mul_of_pos_right reduced positive)
  have remainder : value ≤ reduced*2^power + 16 := by
    unfold reduced
    rw [Nat.mul_comm]
    have := Nat.div_add_mod value (2^power)
    have := Nat.mod_lt value positive
    omega
  have diff := discard value (reduced*2^power) base (Nat.div_mul_le_self _ _) remainder
  rw [shift reduced power (by unfold reduced; omega), abs_le] at diff
  rw [abs_le] at bound ⊢
  change -3 ≤ target value - ((series reduced:ℝ) + power * Real.log 2 * 10^15) ∧ _
  constructor <;> linarith

def normalize (value : ℕ) : ℤ :=
  if value ≥ 16000000000000000000 then (series (value / 16):ℤ) + 2772588722239781 else
  if value ≥ 8000000000000000000 then (series (value / 8):ℤ) + 2079441541679836 else
  if value ≥ 4000000000000000000 then (series (value / 4):ℤ) + 1386294361119891 else
  if value ≥ 2000000000000000000 then (series (value / 2):ℤ) + 693147180559945 else
  lift32 value

theorem normalize_error (value : ℕ) (lo : 0 < value) (hi : value ≤ 18446744073709551615) :
    |target value - normalize value| ≤ 8 := by
  unfold normalize
  split
  · have bound := down value 4 (by omega) (by omega) (by decide)
    rw [abs_le] at bound ⊢
    norm_num at bound ⊢
    constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]
  split
  · have bound := down value 3 (by omega) (by omega) (by decide)
    rw [abs_le] at bound ⊢
    norm_num at bound ⊢
    constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]
  split
  · have bound := down value 2 (by omega) (by omega) (by decide)
    rw [abs_le] at bound ⊢
    norm_num at bound ⊢
    constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]
  split
  · have bound := down value 1 (by omega) (by omega) (by decide)
    rw [abs_le] at bound ⊢
    norm_num at bound ⊢
    constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]
  exact lift32_error value lo (by omega)

theorem offset_error :
    |Real.log (10^9) * 10^15 - 20723265836946411| ≤ 30 := by
  have bound := series_error 1250000000000000000 (by decide) (by decide)
  rw [show series 1250000000000000000 = 223143551314209 by decide +kernel, abs_le] at bound
  push_cast at bound
  rw [Real.log_pow, show (10:ℝ) = (1250000000000000000 / 10^18) * 2^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, abs_le]
  norm_num at bound ⊢
  constructor <;> linarith [FixedExp.log_two.1, FixedExp.log_two.2]

def rounded (value : ℤ) : ℤ :=
  if value < 0 then -((-value + 500000) / 1000000) else (value + 500000) / 1000000

theorem rounding (value : ℤ) :
    |(value:ℝ) - (rounded value:ℝ)*1000000| ≤ 500000 := by
  have bound : |value - rounded value * 1000000| ≤ 500000 := by
    rw [abs_le]
    unfold rounded
    split <;> omega
  exact_mod_cast bound

def billionths (value : ℕ) := rounded (normalize value + 20723265836946411)

theorem accurate (value : ℕ) (lo : 0 < value) (hi : value ≤ 18446744073709551615) :
    |Real.log ((value:ℝ)/10^9)*10^9 - billionths value| ≤ 500038/1000000 := by
  have bound := normalize_error value lo hi
  have correction := offset_error
  have final := rounding (normalize value + 20723265836946411)
  have positive : 0 < (value:ℝ) := by positivity
  have changeScale : Real.log ((value:ℝ)/10^9) =
      Real.log ((value:ℝ)/10^18) + Real.log (10^9) := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  unfold target at bound
  unfold billionths
  rw [changeScale]
  rw [abs_le] at bound correction final ⊢
  push_cast at final
  norm_num at bound correction final ⊢
  constructor <;> linarith only [bound.1, bound.2, correction.1, correction.2, final.1, final.2]

#print axioms accurate
end FixedLog
