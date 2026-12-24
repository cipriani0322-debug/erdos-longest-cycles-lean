module
public import Cold
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

variable {K : ℕ}

theorem heat_bounds (j : ℕ) (μ : ProbabilityMeasure ℝ)
    (h : ∀ᵐ x ∂(μ : Measure ℝ), x ≤ (K:ℝ)+1) :
    (∫ z, cut K z ∂(μ.prod μ : Measure (ℝ × ℝ))) ≤ heat K j μ ∧
    heat K j μ ≤ (∫ z, cut K z ∂(μ.prod μ : Measure (ℝ × ℝ))) + log 5/temp j := by
  let ν : Measure (ℝ × ℝ) := μ.prod μ
  have it : Integrable (cut K) ν := (integrable_const _).mono' (by unfold cut; fun_prop)
    (.of_forall (cut_bound K))
  have iu := it.add (integrable_const (μ := ν) (log 5/temp j))
  have bh := (pair_bound μ h).mono fun z hz ↦ soft_bound j z hz
  have ih : Integrable (soft K j) ν := by
    apply iu.mono_nonneg (by
      apply Continuous.aestronglyMeasurable
      unfold soft
      dsimp
      fun_prop (disch := intros; positivity)) _ (bh.mono fun z hz ↦ hz.2)
    exact bh.mono fun z hz ↦ le_trans (le_min (le_max_right ..) (by positivity) :
      0 ≤ cut K z) hz.1
  refine ⟨integral_mono_ae it ih (bh.mono fun _ hz ↦ hz.1),?_⟩
  have up := integral_mono_ae ih iu (bh.mono fun _ hz ↦ hz.2)
  simp only [Pi.add_apply, integral_add it (integrable_const _),integral_const,probReal_univ,
    one_smul] at up
  exact up

theorem cold_limit {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (ν : ℕ → ProbabilityMeasure ℝ) {μ : ProbabilityMeasure ℝ} (hν : Tendsto ν atTop (𝓝 μ))
    (h : ∀ n, ∀ᵐ x ∂(ν n : Measure ℝ), x ≤ (K:ℝ)+1)
    (hs : ∀ᵐ x ∂(μ : Measure ℝ), x ≤ (K:ℝ)) :
    Tendsto (fun n ↦ heat K (u n) (ν n)) atTop (𝓝 (incrementValue μ)) := by
  have pair : Tendsto (fun n ↦ (ν n).prod (ν n)) atTop (𝓝 (μ.prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hν.prodMk_nhds hν)
  have cv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp pair (testCut K)
  change Tendsto (fun n ↦ ∫ z, cut K z ∂((ν n).prod (ν n) : Measure (ℝ × ℝ))) atTop
    (𝓝 (∫ z, cut K z ∂(μ.prod μ : Measure (ℝ × ℝ)))) at cv
  have eq : (∫ z, cut K z ∂(μ.prod μ : Measure (ℝ × ℝ))) = incrementValue μ := by
    apply integral_congr_ae
    apply (pair_bound μ hs).mono
    intro z hz
    exact min_eq_left (max_le (by linarith [hz.1,hz.2]) (by positivity))
  rw [eq] at cv
  have ct : Tendsto temp atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ ↦ (j:ℝ)) (fun _ ↦ by unfold temp; linarith)
      tendsto_natCast_atTop_atTop
  have upper := cv.add ((ct.comp hu).const_div_atTop (log 5))
  rw [add_zero] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le cv upper
    (fun n ↦ (heat_bounds _ _ (h n)).1) (fun n ↦ (heat_bounds _ _ (h n)).2)

end LongCycles
