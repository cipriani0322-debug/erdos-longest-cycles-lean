module
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

def weight (N : ℕ) (p : ℝ) (k : ℕ) := p^k * (1-p)^(N-k) * (N.choose k : ℝ)

theorem weight_step {N k : ℕ} (hk : k < N) (p : ℝ) :
    weight N p (k+1) * ((k+1:ℝ)*(1-p)) = weight N p k * (((N:ℝ)-k)*p) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk.le] at h
  unfold weight
  rw [show N-k=N-(k+1)+1 by omega, pow_succ (1-p), pow_succ p]
  calc
    _ = p^k * p * (1-p)^(N-(k+1)) * (1-p) * ((N.choose (k+1) : ℝ)*(k+1)) := by ring
    _ = _ := by rw [h]; ring

/-- A one-sided comparison of adjacent binomial probabilities suffices. -/
theorem weight_lower {N m : ℕ} {p d : ℝ} (hp : 0 < p) (h1 : p < 1) (hm : m ≤ N)
    (hd : 0 ≤ d) (hi : (N+1:ℝ)*p ≤ m+1)
    (lo : ∀ k : ℕ, k < m → ((k:ℝ)+1)*(1-p) ≤ (1+d)*(((N:ℝ)-k)*p)) :
    1 ≤ ((N:ℝ)+1) * exp (m*d) * weight N p m := by
  have w (j : ℕ) : 0 ≤ weight N p j := by
    have := sub_pos.mpr h1
    unfold weight
    positivity
  have down (k : ℕ) (hk : k ≤ N) (h : m ≤ k) : weight N p k ≤ weight N p m := by
    induction k,h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      apply le_trans _ (ih (by omega))
      have ii : (m:ℝ) ≤ i := by exact_mod_cast hi
      apply le_of_mul_le_mul_right _ (mul_pos (show 0 < (i:ℝ)+1 by positivity) (sub_pos.mpr h1))
      rw [weight_step (by omega)]
      exact mul_le_mul_of_nonneg_left (by linarith) (w i)
  have up (j k : ℕ) (hj : k+j = m) :
      weight N p k ≤ exp (j*d) * weight N p m := by
    induction j generalizing k with
    | zero => simp at hj; subst k; simp
    | succ j ih =>
      have ht : k < m := by omega
      have lt : (k:ℝ) < N := by exact_mod_cast (show k < N by omega)
      have step : weight N p k ≤ (1+d) * weight N p (k+1) := by
        apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr lt) hp)
        rw [← weight_step (by omega), mul_assoc (1+d), mul_left_comm (1+d) (weight _ _ _)]
        exact mul_le_mul_of_nonneg_left (lo k ht) (w _)
      apply step.trans
      rw [Nat.cast_succ, add_mul (j:ℝ), one_mul, exp_add, mul_comm (exp _), mul_assoc]
      exact mul_le_mul (by linarith [add_one_le_exp d]) (ih (k+1) (by omega)) (w _)
        (exp_pos _).le
  have all (k : ℕ) (hk : k ∈ Finset.range (N+1)) :
      weight N p k ≤ exp (m*d) * weight N p m := by
    rcases le_total k m with h | h
    · apply le_trans (up (m-k) k (by omega))
      have hle : ((m-k:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m k
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hle hd)) (w _)
    · apply le_trans (down k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) h)
      exact le_mul_of_one_le_left (w _) (Real.one_le_exp (by positivity))
  have a := Finset.sum_le_sum all
  unfold weight at a ⊢
  rw [← add_pow, show p+(1-p) = 1 by ring, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc] at a
  exact a

