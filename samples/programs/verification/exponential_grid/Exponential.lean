import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Grid

def horner (p : ℕ) : ℕ → ℕ
  | 0 => 10^15
  | k+1 => 10^15 + horner p k * p / (512 * (16-k))

def answer (p : ℕ) := Id.run do
  let high := horner p 16 / 10^9
  let low := horner p 16 % 10^9
  let cross := 2 * high * low + low * low / 10^9
  return (high * high * 10^6 + cross / 1000 + 500000000) / 10^9

def numerator (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => numerator p k * (512 * (k+1)) + p^(k+1)

def denom (k : ℕ) := 512^k * k.factorial

def good (p : ℕ) : Bool :=
  let center := answer p * (denom 16)^2 * 1000000
  let total := (numerator p 16)^2 * 10^15
  let margin := (denom 16)^2 * 499920
  decide (center < total + margin ∧ total < center + margin)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem allGood : ∀ p : Fin 513, good p.val = true := by decide +kernel

theorem exact_sum (p k : ℕ) :
    (∑ m ∈ Finset.range (k+1), ((p:ℝ)/512)^m / m.factorial) =
    (numerator p k : ℝ) / denom k := by
  induction k with
  | zero => simp [numerator, denom]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [numerator, denom, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, div_pow, pow_succ]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp

theorem accurate (i : Fin 513) :
    |Real.exp ((i.val : ℝ)/256) - (answer i.val : ℝ)/1000000000| < 1/2000000000 := by
  have hi : (i.val : ℝ) ≤ 512 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hx : |(i.val : ℝ)/512| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have he := Real.exp_bound hx (n := 17) (by decide)
  rw [show 17 = 16 + 1 by rfl, exact_sum] at he
  have hp : |(i.val : ℝ)/512| ^ 17 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have err : |Real.exp ((i.val : ℝ)/512) - (numerator i.val 16 : ℝ)/denom 16| ≤
      10 / 10^15 := by
    refine he.trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right hp (by positivity))
    norm_num [Nat.factorial]
  have bound := Real.exp_bound' (x := (i.val : ℝ)/512) (by positivity)
    (le_trans (le_abs_self _) hx) (n := 1) (by decide)
  simp at bound
  have factor : |Real.exp ((i.val : ℝ)/512) + (numerator i.val 16 : ℝ)/denom 16| ≤ 8 := by
    rw [abs_le]
    obtain ⟨left, right⟩ := abs_le.mp err
    constructor <;> linarith [Real.exp_pos ((i.val : ℝ)/512)]
  have squareErr : |Real.exp ((i.val : ℝ)/256) - (numerator i.val 16 : ℝ)^2/(denom 16 : ℝ)^2| ≤
      80 / 10^15 := by
    rw [show (i.val : ℝ)/256 = i.val/512 + i.val/512 by ring, Real.exp_add,
      ← sq, ← div_pow, sq_sub_sq, abs_mul]
    exact (mul_le_mul factor err (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h := allGood i
  simp only [good, decide_eq_true_eq] at h
  have hc : (answer i.val : ℝ) * (denom 16 : ℝ)^2 * 1000000 <
      (numerator i.val 16 : ℝ)^2 * 10^15 + (denom 16 : ℝ)^2 * 499920 := by exact_mod_cast h.1
  have ht : (numerator i.val 16 : ℝ)^2 * 10^15 <
      (answer i.val : ℝ) * (denom 16 : ℝ)^2 * 1000000 + (denom 16 : ℝ)^2 * 499920 := by exact_mod_cast h.2
  have hd : (0:ℝ) < (denom 16 : ℝ)^2 := by unfold denom; positivity
  have near : |(numerator i.val 16 : ℝ)^2/(denom 16 : ℝ)^2 - (answer i.val : ℝ)/1000000000| <
      499920 / 10^15 := by
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]
      linarith only [hc]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]
      linarith only [ht]
  refine lt_of_le_of_lt (abs_sub_le _ ((numerator i.val 16 : ℝ)^2/(denom 16 : ℝ)^2) _) ?_
  linarith only [squareErr, near]

#print axioms accurate

-- Even a one-billionth change to the last row violates the error bound.
theorem wrong_endpoint : ¬ |Real.exp 2 - (7389056100 : ℝ)/1000000000| < 1/2000000000 := by
  have endpoint := accurate ⟨512, by decide⟩
  have value : answer 512 = 7389056099 := by decide +kernel
  change |Real.exp ((512 : ℕ) / (256 : ℝ)) - (answer 512 : ℝ)/1000000000| < _ at endpoint
  rw [value] at endpoint
  norm_num at endpoint
  intro wrong
  have lower := (abs_lt.mp wrong).1
  have upper := (abs_lt.mp endpoint).2
  linarith

-- Compare the sample runner's exact LF-delimited bytes to the proven answers.
#guard (include_str "expected_stdout.txt") ==
  String.join ((List.range 513).map fun index => s!"{answer index}\n")

end Grid
