module
public import TreeLaw
public import TestLower
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


variable {i r : ℕ}

def prediction (p : Param) (z : Pair r) :=
  triple (refVal p z.1.val) (refVal p z.2.val)

def expect (p : Param) (μ : Prob) (f : Moments → ℝ) :=
  ∫ z, f (independent p.K p.j z) ∂(μ.prod μ : Measure (ℝ × ℝ))

theorem indep_cont (K j : ℕ) : Continuous (independent K j) := by
  unfold independent unmatched
  fun_prop

theorem prob_pair (hc : 0 ≤ c) (z : Pair r) :
    ((pgw hc r).prod (pgw hc r) : Measure (Pair r)).real {z} = probW c z := by
  rcases z with ⟨x,y⟩
  rw [Measure.real_def,ProbabilityMeasure.toMeasure_prod,← Set.singleton_prod_singleton,
    Measure.prod_prod,pgw_single,pgw_single,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (weight_nn hc _),ENNReal.toReal_ofReal (weight_nn hc _)]
  rfl

theorem pair_sum_eq (p : Param) (hc : 0 ≤ c) (r : ℕ)
    (f : Moments → ℝ) (cf : Continuous f) {B : ℝ} (hf : ∀ z, ‖f z‖ ≤ B) :
    expect p (marginal p hc r) f = ∑' z : Pair r, probW c z * f (prediction p z) := by
  let μ : Measure (Pair r) := ((pgw hc r).prod (pgw hc r))
  have m : Measurable (@signal r p) := measurable_of_countable _
  have it : Integrable (fun z : Pair r ↦ f (prediction p z)) μ :=
    (integrable_const B).mono' (measurable_of_countable _).aestronglyMeasurable
      (.of_forall fun z ↦ hf _)
  unfold expect marginal
  rw [ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_map,
    Measure.map_prod_map _ _ m m,integral_map (f := fun z ↦ f (independent p.K p.j z)) (m.prodMap m).aemeasurable
      (cf.comp (indep_cont _ _)).aestronglyMeasurable]
  change (∫ z, f (prediction p z) ∂μ) = _
  rw [integral_countable it]
  exact tsum_congr fun z ↦ by rw [show μ.real {z} = _ from prob_pair hc z,smul_eq_mul]

theorem pred_box (p : Param) (z : Pair r) : box (prediction p z) := by
  have a := (admits_ref p z.1.val).range
  have b := (admits_ref p z.2.val).range
  exact ⟨a,b,mul_nonneg a.1 b.1,(mul_le_mul a.2 b.2 b.1 (by norm_num)).trans (by norm_num)⟩

theorem box_compact : IsCompact {z | box z} :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem expect_cont (p : Param) {μ : Prob} {ν : ℕ → Prob}
    (cv : Tendsto ν atTop (𝓝 μ)) (f : Moments → ℝ) (cf : Continuous f)
    {B : ℝ} (hf : ∀ z, ‖f z‖ ≤ B) :
    Tendsto (fun n ↦ expect p (ν n) f) atTop (𝓝 (expect p μ f)) := by
  have cp : Tendsto (fun n ↦ (ν n).prod (ν n)) atTop (𝓝 (μ.prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (cv.prodMk_nhds cv)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp cp
    (BoundedContinuousFunction.ofNormedAddCommGroup _ (cf.comp (indep_cont p.K p.j))
      B (fun _ ↦ hf _))
end Local
end LongCycles
