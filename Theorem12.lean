module
public import FixedLaw
public import AllTests
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


theorem tight_marginal (p : Param) (hc : 0 ≤ c) :
    DegreeControl p.K c (fun r ↦ marginal p hc (r+1)) := by
  intro r d
  dsimp only
  rw [marginal_succ]
  let S := bounded_root p.K d
  have m : MeasurableSet S := measurableSet_Icc
  let f := S.indicator (1 : ℝ → ℝ)
  have hm : Measurable f := measurable_const.indicator m
  have hf (x : ℝ) : f x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases p : x ∈ S <;> simp [f,p]
  have h := iteration p hc (marginal p hc r) hm hf
  have one (k : ℕ) (hk : k ∈ Finset.range d) : (∫ x, f (warm p.K p.j x) ∂iid (marginal p hc r) k) = 1 := by
    have hd : (k:ℝ)+2 ≤ d+2 := by gcongr; exact (Finset.mem_range.mp hk).le
    have sub : bounded_root p.K k ⊆ S := Set.Icc_subset_Icc
      (by linarith [log_le_log (by positivity) hd]) le_rfl
    have hh (x : Fin k → ℝ) : f (warm p.K p.j x) = 1 :=
      Set.indicator_of_mem (sub (warm_support _ _ _)) _
    simp_rw [hh]
    simp
  unfold Mix at h
  have e := h.summable.sum_le_tsum (Finset.range d) (fun k _ ↦
    mul_nonneg (wt_nn hc k) (integral_nonneg fun x ↦ (hf _).1))
  rw [h.tsum_eq,show (∫ x, f x ∂(iterate p hc (marginal p hc r) : Measure ℝ)) = _ from integral_indicator_one m] at e
  exact le_trans (Finset.sum_le_sum fun k hk ↦ by rw [one k hk,mul_one]) e

/-- Two consecutive depths give the same limiting marginal, hence a fixed point. -/
theorem local_tree : Rec.LocalTree := by
  intro i j c hc
  let p := par i j
  let s := fun r ↦ marginal p hc (r+1)
  have compact : IsCompact (closure (Set.range s)) :=
    compact_laws (tight_marginal p hc)
  obtain ⟨μ,_,u,hu,cv⟩ := compact.tendsto_subseq (x := s)
    (fun n ↦ subset_closure (Set.mem_range_self _))
  obtain ⟨ν,_,v,hv,cv'⟩ := compact.tendsto_subseq (x := fun n ↦ s (u n+1))
    (fun n ↦ subset_closure (Set.mem_range_self _))
  have a : (gadget i).Joint j c μ := joint_cluster hc hu.tendsto_atTop cv
  have b : (gadget i).Joint j c ν :=
    joint_cluster (u := fun n ↦ u (v n)+1) hc
      (tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) (hu.tendsto_atTop.comp hv.tendsto_atTop)) cv'
  have next : Tendsto (fun n ↦ iterate p hc (s (u (v n)))) atTop (𝓝 ν) := by
    simp only [s,← marginal_succ]
    exact cv'
  have fix : μ = iterate p hc μ := (joint_unique a b).trans
    (iter_limit p hc (s := fun n ↦ s (u (v n))) (cv.comp hv.tendsto_atTop) next)
  refine ⟨μ,a,?_⟩
  intro f hm hf
  have law := iteration p hc μ hm hf
  rw [← fix] at law
  exact law

end Local

universe u

/-- Bai and Wu, Theorem 1.2. Both random graph models and both observables
share one limiting profile, on every coupling of the given marginals. -/
theorem theorem12 : Theorem12.{u} := Rec.of_local_tree Local.local_tree

#check theorem12
#print axioms Local.local_tree
#print axioms theorem12

end LongCycles
