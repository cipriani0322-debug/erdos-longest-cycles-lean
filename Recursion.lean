module
public import Thinning
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

namespace Marks
open ErdosAudit
variable {K : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {c z : ℝ}

/-- The event that the right side of (5.2) is at least z. For z ≤ 1-K
the existence condition is redundant on the support, including d = 0. -/
def threshold (K : ℕ) (z : ℝ) (d : ℕ) : Set (Fin d → ℝ) :=
  {x | z ≤ K ∧ (z ≤ 1-K ∨ ∃ i, z-1 ≤ x i) ∧ x ∈ few (Set.Ioi (-z)) d}

def RDE (μ : Measure ℝ) (K : ℕ) (c : ℝ) : Prop :=
  (∀ᵐ x ∂μ, -(K:ℝ) ≤ x ∧ x ≤ K) ∧
  ∀ z, HasSum (fun d ↦ wt c d * (iid μ d).real (threshold K z d)) (tail μ z)

theorem positive (h : RDE μ K c) (hz : 1-(K:ℝ) < z) (ht : z ≤ K) (hp : -z < z-1) :
    tail μ z = c * tail μ (z-1) * exp (-(c*μ.real (Set.Ioi (-z)))) := by
  have sub : Set.Ici (z-1) ⊆ Set.Ioi (-z) := Set.Ici_subset_Ioi.mpr hp
  apply (h.2 z).unique
  apply (sum_single μ c measurableSet_Ici measurableSet_Ioi sub).congr_fun
  intro d
  have e : threshold K z d = single (Set.Ici (z-1)) (Set.Ioi (-z)) d := by
    ext x
    constructor
    · rintro ⟨_,he,hf⟩
      obtain ⟨i,hi⟩ := he.resolve_left hz.not_ge
      exact Set.mem_iUnion.mpr ⟨i,hi,fun j hj hj' ↦ hj (hf j i hj' (sub hi))⟩
    · intro he
      obtain ⟨i,hi,hj⟩ := Set.mem_iUnion.mp he
      refine ⟨ht,Or.inr ⟨i,hi⟩,?_⟩
      intro j k hj' hk'
      have hj1 : j = i := by by_contra ne; exact hj j ne hj'
      have hk1 : k = i := by by_contra ne; exact hj k ne hk'
      exact hj1.trans hk1.symm
  rw [e]

theorem negative (h : RDE μ K c) (hz : 1-(K:ℝ) < z) (ht : z ≤ K) (hp : z-1 ≤ -z) :
    tail μ z = q (c*μ.real (Set.Ioi (-z))) - exp (-(c*tail μ (z-1))) := by
  apply (h.2 z).unique
  apply ((sum_few μ c (measurableSet_Ioi (a := -z))).sub
    (sum_none μ c (measurableSet_Ici (a := z-1)))).congr_fun
  intro d
  have sub : noneIn (Set.Ici (z-1)) d ⊆ few (Set.Ioi (-z)) d := by
    intro x hx i j hi _
    exact (hx i (hp.trans (le_of_lt hi))).elim
  have e : threshold K z d = few (Set.Ioi (-z)) d \ noneIn (Set.Ici (z-1)) d := by
    ext x
    simp only [threshold,Set.mem_ofPred_eq,ht,hz.not_ge,false_or,true_and,Set.mem_sdiff,
      noneIn,Set.mem_Ici,not_forall,not_not]
    exact and_comm
  rw [e, measureReal_sdiff sub (none_meas measurableSet_Ici _),mul_sub]

theorem terminal (h : RDE μ K c) (hz : z ≤ 1-(K:ℝ)) (ht : z ≤ K) :
    tail μ z = q (c*μ.real (Set.Ioi (-z))) := by
  apply (h.2 z).unique
  apply (sum_few μ c measurableSet_Ioi).congr_fun
  intro d
  simp [threshold,hz,ht]

theorem one_child (h : RDE μ K c) (hc : 0 < c) (ht : z ≤ K) :
    c*exp (-c)*tail μ (z-1) ≤ tail μ z := by
  have sub : single (Set.Ici (z-1)) (Set.Ici (z-1)) 1 ⊆ threshold K z 1 := by
    intro x hx
    obtain ⟨i,hi,_⟩ := Set.mem_iUnion.mp hx
    exact ⟨ht,Or.inr ⟨i,hi⟩,fun _ _ _ _ ↦ Subsingleton.elim ..⟩
  have aux := (h.2 z).summable.le_tsum 1 (fun d _ ↦ by
    exact mul_nonneg (by unfold wt; positivity) measureReal_nonneg)
  rw [(h.2 z).tsum_eq] at aux
  apply le_trans _ aux
  apply le_trans _ (mul_le_mul_of_nonneg_left (measureReal_mono (μ := iid μ 1) sub)
    (by unfold wt; positivity))
  rw [single_prob μ measurableSet_Ici measurableSet_Ici (Set.Subset.refl _)]
  norm_num [wt,tail]
  rw [mul_comm c (exp (-c))]

