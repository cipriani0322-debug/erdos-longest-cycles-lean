module
public import Paths
public import Transfer
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

universe u

theorem eventually_large (a : ℝ) : ∀ᶠ n : ℕ in atTop, a < (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop a)

theorem weighted_summable {a : ℝ} (ha : 0 < a) {f : ℕ → ℝ} (hnn : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n : ℕ in atTop, f n ≤ n * exp (-a*n)) :
    Summable fun n : ℕ ↦ ((n.choose 2:ℝ)+1) * f n := by
  have he : ‖exp (-a)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]
    linarith
  apply Summable.of_norm_bounded_eventually
    ((summable_pow_mul_geometric_of_norm_lt_one 3 he).mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h, eventually_large 1] with n hf hn
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hnn n)),
      ← Real.exp_nat_mul, mul_comm (n:ℝ) (-a)]
  apply le_trans (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n.choose 2:ℝ)+1))
  rw [Nat.cast_choose_two, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  nlinarith [show 1 ≤ (n:ℝ)^2 by nlinarith, mul_nonneg (sub_nonneg.mpr hn.le)
    (show 0 ≤ (n:ℝ)^2 by positivity)]

theorem near_threshold {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) (he1 : ε ≤ 1)
    (hc' : c ≤ 1 + ε^2/8) :
    Summable fun n : ℕ ↦ ((n.choose 2:ℝ)+1) * (bin n c).real (Bad n 0 ε) := by
  apply weighted_summable (a := ε^2/8) (by positivity) (fun n ↦ measureReal_nonneg)
  filter_upwards [eventually_large c, eventually_large (2/ε)] with n hn hn'
  have np : (0:ℝ) < n := by linarith
  have hlarge : 2 ≤ ε*n := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hn').le
  have hkn : ⌈ε*n⌉₊ ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left np.le he1)
  apply le_trans _ (longPath hc hc' he hn hkn hlarge (Nat.le_ceil _))
  refine measureReal_mono ?_
  intro G hg
  change ε ≤ dist (obs G) (0,0) at hg
  rw [obs, Prod.dist_eq] at hg
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (L G:ℝ)/n),
    abs_of_nonneg (by positivity : 0 ≤ (P G:ℝ)/n)] at hg
  have hLP : (L G:ℝ)/n ≤ (P G:ℝ)/n :=
    div_le_div_of_nonneg_right (by exact_mod_cast L_le_P G) np.le
  rw [max_eq_right hLP] at hg
  exact Nat.ceil_le.mpr ((le_div_iff₀ np).mp hg)

theorem small_tail {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) : TailControl c 0 := by
  intro ε he
  have h := near_threshold hc (lt_min he zero_lt_one) (min_le_right ε 1)
    (by nlinarith [sq_nonneg (min ε 1)])
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) measureReal_nonneg) ?_ h
  intro n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact measureReal_mono (fun G hg ↦ (min_le_left ε 1).trans hg)

/-- The whole probabilistic conclusion of Theorem 1.2 on the closed interval [0,1]. -/
theorem subcritical {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    Both.{u} (fun n ↦ bin n c) 0 ∧ Both.{u} (fun n ↦ fixed n c) 0 :=
  ⟨(small_tail hc hc').binomial, (small_tail hc hc').uniform hc⟩

end LongCycles
