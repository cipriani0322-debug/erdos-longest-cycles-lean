module
public import TwoRoots
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

def overflow (v : ℝ) := min 1 (max (v-2) 0)

theorem overflow_cont : Continuous overflow := by unfold overflow; fun_prop

theorem overflow_zero {μ : ProbabilityMeasure ℝ} {K j : ℕ}
    (h : (∫ z, overflow (independent K j z).1 ∂(μ.prod μ : Measure (ℝ × ℝ))) = 0) :
    ∀ᵐ x ∂(μ : Measure ℝ), unmatched K j x ≤ 2 := by
  let f (x : ℝ) := overflow (unmatched K j x)
  have hf : Continuous f := overflow_cont.comp (by unfold unmatched; fun_prop)
  have nn (x : ℝ) : 0 ≤ f x := le_min zero_le_one (le_max_right ..)
  have int : Integrable f (μ : Measure ℝ) := by
    apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    exact .of_forall fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (nn x)]; exact min_le_left ..
  have eq : (∫ z, f z.1 ∂(μ.prod μ : Measure (ℝ × ℝ))) = ∫ x, f x ∂(μ : Measure ℝ) := by
    rw [ProbabilityMeasure.toMeasure_prod, ← integral_map
      (μ := (μ : Measure ℝ).prod (μ : Measure ℝ)) measurable_fst.aemeasurable (f := f)
      hf.aestronglyMeasurable,measurePreserving_fst.map_eq]
  have zero : (∫ x, f x ∂(μ : Measure ℝ)) = 0 := eq.symm.trans h
  filter_upwards [(integral_eq_zero_iff_of_nonneg nn int).mp zero] with x hx
  by_contra! gt
  have hp : 0 < f x := lt_min zero_lt_one (lt_max_of_lt_left (sub_pos.mpr gt))
  exact hp.ne hx.symm

end LongCycles
