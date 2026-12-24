module
public import Pattern
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


variable {r : ℕ}

theorem pgw_single (hc : 0 ≤ c) (t : Pattern r) :
    (pgw hc r : Measure (Pattern r)) {t} = ENNReal.ofReal (weight c t.val) := by
  induction r with
  | zero =>
    rw [Pattern.only_leaf t]
    change Measure.dirac Pattern.leaf {Pattern.leaf} = ENNReal.ofReal (weight c .tip)
    simp [weight]
  | succ r ih =>
    obtain ⟨d,b,rfl⟩ := Pattern.onto t
    rw [pgw,blend]
    change (Measure.sum fun k ↦ ENNReal.ofReal (wt c k) •
      (brood (pgw hc r) k : Measure (Pattern (r+1)))) _ = _
    rw [Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single d]
    · simp only [Measure.smul_apply,smul_eq_mul,brood,ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        show (@Pattern.node r d) ⁻¹' {Pattern.node d b} = {b} by
          ext z; exact (Pattern.node_inj r d).eq_iff]
      change _ * Measure.pi (fun _ : Fin d ↦ (pgw hc r : Measure (Pattern r))) {b} =
        ENNReal.ofReal (weight c (.grow d (fun i ↦ (b i).val)))
      rw [Measure.pi_singleton,weight,ENNReal.ofReal_mul (wt_nn hc _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ weight_nn hc _)]
      simp only [ih]
    · intro k hk
      have eq : (@Pattern.node r k) ⁻¹' {Pattern.node d b} = ∅ := by
        ext z
        exact iff_of_false (fun h ↦ hk (Pattern.node_deg h)) (by simp)
      simp only [Measure.smul_apply,smul_eq_mul,brood,ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        eq,measure_empty,mul_zero]

def signal (p : Param) (t : Pattern r) := center p t.val
def marginal (p : Param) (hc : 0 ≤ c) (r : ℕ) : Prob :=
  (pgw hc r).map (signal p)

def iterate (p : Param) (hc : 0 ≤ c) (μ : Prob) : Prob :=
  blend hc fun d ↦ (ProbabilityMeasure.pi (fun _ : Fin d ↦ μ)).map (warm p.K p.j)

theorem iteration (p : Param) (hc : 0 ≤ c) (μ : Prob)
    {f : ℝ → ℝ} (hm : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Mix c (fun d ↦ ∫ x, f (warm p.K p.j x) ∂iid μ d)
      (∫ x, f x ∂(iterate p hc μ : Measure ℝ)) := by
  unfold iterate
  have h := blend_mix hc (fun d ↦ (ProbabilityMeasure.pi (fun _ : Fin d ↦ μ)).map
    (warm p.K p.j)) hm hf
  convert h using 1
  funext d
  exact (integral_map (warm_cont p.K p.j d).measurable.aemeasurable
    hm.aestronglyMeasurable).symm

theorem marginal_succ (p : Param) (hc : 0 ≤ c) (r : ℕ) :
    marginal p hc (r+1) = iterate p hc (marginal p hc r) := by
  apply Subtype.ext
  change Measure.map (@signal (r+1) p) (Measure.sum fun d ↦ ENNReal.ofReal (wt c d) •
    (brood (pgw hc r) d : Measure (Pattern (r+1)))) =
    Measure.sum fun d ↦ ENNReal.ofReal (wt c d) •
      (iid (marginal p hc r) d).map (warm p.K p.j)
  ext S hS
  rw [Measure.map_apply (measurable_of_countable _) hS,
    Measure.sum_apply_of_countable,Measure.sum_apply _ hS]
  apply tsum_congr
  intro d
  simp only [Measure.smul_apply,smul_eq_mul,brood,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_apply (measurable_of_countable _)
    ((measurable_of_countable _) hS),Measure.map_apply (warm_cont p.K p.j d).measurable hS]
  have eq : iid (marginal p hc r) d =
      (Measure.pi (fun _ : Fin d ↦ (pgw hc r : Measure (Pattern r)))).map
        (fun b i ↦ signal p (b i)) :=
    (Measure.pi_map_pi (f := fun _ : Fin d ↦ @signal r p)
      (μ := fun _ ↦ (pgw hc r : Measure (Pattern r)))
      (fun _ ↦ (measurable_of_countable _).aemeasurable)).symm
  rw [eq,Measure.map_apply (measurable_of_countable _)
    ((warm_cont p.K p.j d).measurable hS)]
  rfl
end Local
end LongCycles
