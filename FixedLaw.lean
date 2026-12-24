module
public import TreeLaw
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


variable {i : ℕ} {μ ν : Prob}

theorem prob_ext {g : ℝ → ℝ} (cg : Continuous g) (hg : StrictMono g)
    (eq : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      (∫ x, f (g x) ∂(μ : Measure ℝ)) = ∫ x, f (g x) ∂(ν : Measure ℝ)) : μ = ν := by
  apply Subtype.ext
  apply Measure.ext_of_Ici (μ : Measure ℝ) (ν : Measure ℝ)
  intro t
  have cf (m) : Continuous (ramp (g t) m) := by unfold ramp clip; fun_prop
  have limit (ρ : Prob) : Tendsto
      (fun m ↦ ∫ x, ramp (g t) m (g x) ∂(ρ : Measure ℝ)) atTop
        (𝓝 ((ρ : Measure ℝ).real (Set.Ici t))) := by
    rw [← integral_indicator_one measurableSet_Ici]
    refine expectation_limit (F := fun m x ↦ ramp (g t) m (g x))
      (fun m ↦ ((cf m).comp cg).measurable) (fun _ _ ↦ clip_unit _) ?_
    intro x
    have h := ramp_limit (g t) (g x)
    simpa [Set.indicator,hg.le_iff_le] using h
  have e := limit μ
  simp_rw [fun m ↦ eq _ (cf m) (fun _ ↦ clip_unit _)] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (tendsto_nhds_unique e (limit ν))

theorem joint_unique (a : (gadget i).Joint j c μ) (b : (gadget i).Joint j c ν) : μ = ν := by
  have cg : Continuous (unmatched (i+2) j) := by unfold unmatched; fun_prop
  have sg : StrictMono (unmatched (i+2) j) := fun x y h ↦ exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (temp_pos _))
  apply prob_ext cg sg
  intro f cf _
  have e := tendsto_nhds_unique (a (fun z ↦ f z.1) (cf.comp continuous_fst))
    (b _ (cf.comp continuous_fst))
  have m (ρ : Prob) :
      (∫ z, f (independent (i+2) j z).1 ∂(ρ.prod ρ : Measure (ℝ × ℝ))) =
        ∫ x, f (unmatched (i+2) j x) ∂(ρ : Measure ℝ) := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact (integral_map (μ := (ρ : Measure ℝ).prod (ρ : Measure ℝ))
      measurable_fst.aemeasurable (f := fun x ↦ f (unmatched (i+2) j x))
      (cf.comp cg).aestronglyMeasurable).symm.trans (by rw [measurePreserving_fst.map_eq])
  exact (m μ).symm.trans (e.trans (m ν))

theorem iter_limit (p : Param) (hc : 0 ≤ c) {s : ℕ → Prob}
    (cv : Tendsto s atTop (𝓝 μ)) (cv' : Tendsto (fun n ↦ iterate p hc (s n)) atTop (𝓝 ν)) :
    ν = iterate p hc μ := by
  apply prob_ext (g := id) continuous_id strictMono_id
  intro f cf hf
  have h : Mix c (fun d ↦ ∫ x, f (warm p.K p.j x) ∂iid μ d) (∫ x, f x ∂(ν : Measure ℝ)) :=
    dominated_mix hc (fun n ↦ iteration p hc (s n) cf.measurable hf)
      (fun _ d ↦ expect_unit (cf.comp (warm_cont p.K p.j d)).measurable (fun _ ↦ hf _))
      (fun d ↦ test_iid cv (cf.comp (warm_cont p.K p.j d)) (fun _ ↦ hf _))
      (test_weak cv' cf hf)
  exact HasSum.unique h (iteration p hc μ cf.measurable hf)
end Local
end LongCycles
