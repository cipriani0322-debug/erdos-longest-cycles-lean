module
public import Interpolation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

variable {α : Type} [DecidableEq α] {a : α} {S : Finset α}

def polynomialAvg (S : Finset α) (Y : Set α → ℝ) (p : ℝ) :=
  ∑ T ∈ S.powerset, p^T.card * (1-p)^(S.card-T.card) * Y (T : Set α)

def diffAt (a : α) (Y : Set α → ℝ) (G : Set α) := Y (insert a G) - Y G

def variation (S : Finset α) (Y : Set α → ℝ) (p : ℝ) :=
  ∑ a ∈ S, polynomialAvg (S.erase a) (diffAt a Y) p

theorem polynomial_insert (ha : a ∉ S) (Y : Set α → ℝ) (p : ℝ) :
    polynomialAvg (insert a S) Y p =
      (1-p)*polynomialAvg S Y p + p*polynomialAvg S (fun G ↦ Y (insert a G)) p := by
  unfold polynomialAvg
  rw [Finset.sum_powerset_insert ha,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T ht
  have h := Finset.mem_powerset.mp ht
  have hT : a ∉ T := fun e ↦ ha (h e)
  have hs := Finset.card_le_card h
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hT, Finset.coe_insert,
    show S.card+1-T.card = S.card-T.card+1 by omega, Nat.add_sub_add_right,
    pow_succ, pow_succ]
  ring

theorem variation_insert (ha : a ∉ S) (Y : Set α → ℝ) (p : ℝ) :
    variation (insert a S) Y p =
      (polynomialAvg S (fun G ↦ Y (insert a G)) p - polynomialAvg S Y p) +
      ((1-p)*variation S Y p + p*variation S (fun G ↦ Y (insert a G)) p) := by
  unfold variation
  rw [Finset.sum_insert ha,Finset.erase_insert ha,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  · simp only [polynomialAvg,diffAt,mul_sub,Finset.sum_sub_distrib]
  · apply Finset.sum_congr rfl
    intro b hb
    have neq : b ≠ a := by rintro rfl; contradiction
    rw [Finset.erase_insert_of_ne neq.symm,polynomial_insert (by simp [ha])]
    simp only [diffAt,Set.insert_comm b a]
    rfl

theorem derivative_poly (S : Finset α) (Y : Set α → ℝ) (p : ℝ) :
    HasDerivAt (polynomialAvg S Y) (variation S Y p) p := by
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    rw [show polynomialAvg ∅ Y = fun _ ↦ Y ∅ by ext; simp [polynomialAvg]]
    simpa [variation] using hasDerivAt_const p (Y ∅)
  | @insert a S ha ih =>
    rw [show polynomialAvg (insert a S) Y = _ from funext (polynomial_insert ha Y),
      variation_insert ha]
    convert ((((hasDerivAt_id' p).const_sub 1).mul (ih Y)).add
      ((hasDerivAt_id' p).mul (ih (fun G ↦ Y (insert a G))))) using 1
    ring

omit [DecidableEq α] in
theorem continuous_poly (S : Finset α) (Y : Set α → ℝ) :
    Continuous (polynomialAvg S Y) := by
  unfold polynomialAvg
  fun_prop

theorem continuous_variation (S : Finset α) (Y : Set α → ℝ) :
    Continuous (variation S Y) := continuous_finsetSum _ fun _ _ ↦ continuous_poly _ _




open scoped Classical
variable {n : ℕ}

def response (Y : Graph n → ℝ) (c : ℝ) :=
  2 * (variation Finset.univ Y (c/n) * (1/(n:ℝ)) / n)

theorem continuous_response (Y : Graph n → ℝ) : Continuous (response Y) := by
  have h := continuous_variation Finset.univ Y
  unfold response
  fun_prop

def normalized (Y : Graph n → ℝ) (c : ℝ) := (∫ G, Y G ∂bin n c) / n

theorem normalized_eq {c : ℝ} (hc : 0 ≤ c) (hn : c < n) (Y : Graph n → ℝ) :
    normalized Y c = polynomialAvg Finset.univ Y (c/n) / n := by
  have h := avg_sum (density n c) Finset.univ Y
  rw [avg,Finset.coe_univ,density_val hc hn] at h
  exact congrArg (· / (n:ℝ)) h

theorem integrated_response {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hn : b < n)
    (Y : Graph n → ℝ) :
    (∫ c in Set.Icc a b, response Y c) = 2*(normalized Y b - normalized Y a) := by
  rw [normalized_eq (ha.trans hab) hn,normalized_eq ha (hab.trans_lt hn),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,mul_sub]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun c ↦ 2*(polynomialAvg Finset.univ Y (c/n) / n))
  · intro x _
    exact (((derivative_poly Finset.univ Y (x/n)).comp x
      ((hasDerivAt_id' x).div_const (n:ℝ))).div_const (n:ℝ)).const_mul 2
  · exact (continuous_response Y).intervalIntegrable _ _

end LongCycles
