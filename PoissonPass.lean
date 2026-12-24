module
public import UniformRoot
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


abbrev Prob := ProbabilityMeasure ℝ

def Mix (c : ℝ) (a : ℕ → ℝ) (y : ℝ) := HasSum (fun d ↦ wt c d * a d) y

theorem wt_nn (hc : 0 ≤ c) (d : ℕ) : 0 ≤ wt c d := by unfold wt; positivity

theorem dominated_mix {a : ℕ → ℕ → ℝ} {b y : ℕ → ℝ} {z : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n, Mix c (a n) (y n)) (bound : ∀ n d, a n d ∈ Set.Icc (0:ℝ) 1)
    (hab : ∀ d, Tendsto (fun n ↦ a n d) atTop (𝓝 (b d)))
    (hy : Tendsto y atTop (𝓝 z)) : Mix c b z := by
  let f := fun n d ↦ wt c d * a n d
  let g := fun d ↦ wt c d * b d
  have co (d : ℕ) : Tendsto (fun n ↦ f n d) atTop (𝓝 (g d)) := (hab d).const_mul _
  have h (n d : ℕ) : ‖f n d‖ ≤ wt c d := by
    have w := wt_nn hc d
    obtain ⟨p,q⟩ := bound n d
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg w p)]
    exact mul_le_of_le_one_right w q
  have cv : Tendsto (fun n ↦ ∑' d, f n d) atTop (𝓝 (∑' d, g d)) :=
    tendsto_tsum_of_dominated_convergence (poisson_sum c).summable co (.of_forall h)
  have sm : Summable g := (poisson_sum c).summable.of_norm_bounded fun d ↦
    le_of_tendsto (co d).norm (.of_forall fun n ↦ h n d)
  have e : Tendsto y atTop (𝓝 (∑' d, g d)) :=
    cv.congr' (.of_forall fun n ↦ (ha n).tsum_eq)
  exact (tendsto_nhds_unique e hy) ▸ sm.hasSum

/-- Finite-temperature Poisson recursion (5.1) on logarithmic messages.
The test functions include indicators. -/
def Law (K j : ℕ) (c : ℝ) (ν : Prob) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
    Mix c (fun d ↦ ∫ x, f (warm K j x) ∂iid ν d) (∫ x, f x ∂(ν : Measure ℝ))

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {f : X → ℝ}

theorem norm_unit {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : ‖x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2

theorem integrable_unit (hm : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable f μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (.of_forall fun x ↦ norm_unit (h x))

theorem expect_unit (hm : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun x ↦ (h x).1),?_⟩
  simpa using integral_mono (integrable_unit (μ := μ) hm h) (integrable_const (1:ℝ))
    (fun x ↦ (h x).2)

theorem expectation_limit {F : ℕ → X → ℝ} (hm : ∀ n, Measurable (F n))
    (h : ∀ n x, F n x ∈ Set.Icc (0:ℝ) 1)
    (cv : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
    (fun n ↦ (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ .of_forall fun x ↦ norm_unit (h n x)) (.of_forall cv)
end

theorem test_weak {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {μ : ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure X} (cv : Tendsto ν atTop (𝓝 μ))
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n ↦ ∫ x, f x ∂(ν n : Measure X)) atTop (𝓝 (∫ x, f x ∂(μ : Measure X))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp cv
    (BoundedContinuousFunction.ofNormedAddCommGroup _ hf 1 (fun x ↦ norm_unit (h x)))

theorem test_iid {μ : Prob} {ν : ℕ → Prob} (cv : Tendsto ν atTop (𝓝 μ))
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n ↦ ∫ x, f x ∂iid (ν n) d) atTop (𝓝 (∫ x, f x ∂iid μ d)) := by
  let P : Prob → ProbabilityMeasure (Fin d → ℝ) :=
    fun a ↦ ProbabilityMeasure.pi (fun _ ↦ a)
  have cp : Continuous P :=
    (ProbabilityMeasure.continuous_pi (α := fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_id)
  exact test_weak (cp.continuousAt.tendsto.comp cv) hf h
end Rec
end LongCycles
