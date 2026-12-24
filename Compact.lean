module
public import Heat
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

open Marks

theorem poisson_sum (c : ℝ) : HasSum (wt c) 1 := by
  have e := (NormedSpace.expSeries_div_hasSum_exp c).mul_left (exp (-c))
  rw [← Real.exp_eq_exp_ℝ,← exp_add,neg_add_cancel,exp_zero] at e
  exact e

def bounded_root (K : ℕ) (d : ℕ) := Set.Icc (-((K:ℝ)+3) - log ((d:ℝ)+2)) ((K:ℝ)+1)

/-- The tail estimate from truncating the offspring count at d. -/
def DegreeControl (K : ℕ) (c : ℝ) (ν : ℕ → ProbabilityMeasure ℝ) : Prop :=
  ∀ j d, (∑ k ∈ Finset.range d, wt c k) ≤
    (ν j : Measure ℝ).real (bounded_root K d)

theorem compact_laws {K : ℕ} {c : ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (h : DegreeControl K c ν) :
    IsCompact (closure (Set.range ν)) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε he
  by_cases et : ε = ∞
  · exact ⟨∅,isCompact_empty,fun _ _ ↦ et.symm ▸ le_top⟩
  have ep := ENNReal.toReal_pos he.ne' et
  obtain ⟨d,hd⟩ := ((poisson_sum c).tendsto_sum_nat.eventually_const_lt
    (show 1-ε.toReal < 1 by linarith)).exists
  refine ⟨bounded_root K d,isCompact_Icc,?_⟩
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) et).mp
  rw [← measureReal_def,measureReal_compl (show MeasurableSet (bounded_root K d)
    from measurableSet_Icc),probReal_univ]
  linarith [h j d]

def LimitEquation (K : ℕ) (c : ℝ) (ν : ℕ → ProbabilityMeasure ℝ) : Prop :=
  ∀ (u : ℕ → ℕ) (μ : ProbabilityMeasure ℝ), Tendsto u atTop atTop →
    Tendsto (fun n ↦ ν (u n)) atTop (𝓝 μ) → RDE μ K c

theorem clusters_of_laws {K : ℕ} {c : ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (hk : 2 ≤ K) (hc : 1 < c) (h : DegreeControl K c ν)
    (hi : ∀ j, ∀ᵐ x ∂(ν j : Measure ℝ), x ≤ (K:ℝ)+1)
    (he : LimitEquation K c ν) : Clusters K c (fun j ↦ heat K j (ν j)) := by
  intro g hg
  obtain ⟨μ,_,v,hv,cv⟩ := (compact_laws h).tendsto_subseq
    (x := fun n ↦ ν (g n)) (fun n ↦ subset_closure (Set.mem_range_self (g n)))
  have hgv := hg.comp hv.tendsto_atTop
  have eq := he (g ∘ v) μ hgv cv
  obtain ⟨θ,h1,h2,law⟩ := splitting eq hk (by linarith)
  refine ⟨v,μ,inferInstance,θ,hv.tendsto_atTop,h1,h2,law,?_⟩
  exact cold_limit hgv (fun n ↦ ν (g (v n))) cv (fun n ↦ hi _) (eq.1.mono fun _ hx ↦ hx.2)

end LongCycles
