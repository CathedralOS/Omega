import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Grid

def horner (p : ℕ) : ℕ → ℕ
  | 0 => 10^15
  | k+1 => 10^15 + horner p k * p / (256 * (16-k))

def answer (p : ℕ) := (horner p 16 + 500000) / 1000000

def numerator (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => numerator p k * (256 * (k+1)) + p^(k+1)

def denom (k : ℕ) := 256^k * k.factorial

def good (p : ℕ) : Bool :=
  let center := answer p * denom 16 * 1000000
  let total := numerator p 16 * 10^15
  let margin := denom 16 * 499990
  decide (center < total + margin ∧ total < center + margin)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem allGood : ∀ p : Fin 257, good p.val = true := by decide +kernel

theorem exact_sum (p k : ℕ) :
    (∑ m ∈ Finset.range (k+1), ((p:ℝ)/256)^m / m.factorial) =
    (numerator p k : ℝ) / denom k := by
  induction k with
  | zero => simp [numerator, denom]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [numerator, denom, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, div_pow, pow_succ]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp

theorem accurate (i : Fin 257) :
    |Real.exp ((i.val : ℝ)/256) - (answer i.val : ℝ)/1000000000| < 1/2000000000 := by
  have hi : (i.val : ℝ) ≤ 256 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hx : |(i.val : ℝ)/256| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have he := Real.exp_bound hx (n := 17) (by decide)
  rw [show 17 = 16 + 1 by rfl, exact_sum] at he
  have hp : |(i.val : ℝ)/256| ^ 17 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have err : |Real.exp ((i.val : ℝ)/256) - (numerator i.val 16 : ℝ)/denom 16| ≤
      10 / 10^15 := by
    refine he.trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right hp (by positivity))
    norm_num [Nat.factorial]
  have h := allGood i
  simp only [good, decide_eq_true_eq] at h
  have hc : (answer i.val : ℝ) * denom 16 * 1000000 <
      (numerator i.val 16 : ℝ) * 10^15 + (denom 16 : ℝ) * 499990 := by exact_mod_cast h.1
  have ht : (numerator i.val 16 : ℝ) * 10^15 <
      (answer i.val : ℝ) * denom 16 * 1000000 + (denom 16 : ℝ) * 499990 := by exact_mod_cast h.2
  have hd : (0:ℝ) < denom 16 := by unfold denom; positivity
  have near : |(numerator i.val 16 : ℝ)/denom 16 - (answer i.val : ℝ)/1000000000| <
      499990 / 10^15 := by
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]
      linarith only [hc]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]
      linarith only [ht]
  refine lt_of_le_of_lt (abs_sub_le _ ((numerator i.val 16 : ℝ)/denom 16) _) ?_
  linarith only [err, near]

#print axioms accurate

-- Even a one-billionth change to the last row violates the error bound.
theorem wrong_endpoint : ¬ |Real.exp 1 - (2718281829 : ℝ)/1000000000| < 1/2000000000 := by
  have endpoint := accurate ⟨256, by decide⟩
  have value : answer 256 = 2718281828 := by decide +kernel
  change |Real.exp ((256 : ℕ) / (256 : ℝ)) - (answer 256 : ℝ)/1000000000| < _ at endpoint
  rw [value] at endpoint
  norm_num at endpoint
  intro wrong
  have lower := (abs_lt.mp wrong).1
  have upper := (abs_lt.mp endpoint).2
  linarith

-- Compare the sample runner's exact LF-delimited bytes to the proven answers.
#guard (include_str "expected_stdout.txt") ==
  String.join ((List.range 257).map fun index => s!"{answer index}\n")

end Grid
