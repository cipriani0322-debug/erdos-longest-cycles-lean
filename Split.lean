module
public import Recursion
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

namespace Marks
open ErdosAudit
variable {K : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}

theorem choose_shift (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ ∀ j : ℕ,
      μ.real (Set.Ioi (-(j:ℝ)-θ)) = tail μ (-(j:ℝ)-θ) ∧
      μ.real (Set.Ioi (j+θ)) = tail μ (j+θ) := by
  let A := {t : ℝ | 0 < μ {t}}
  have count : A.Countable := Measure.countable_meas_level_set_pos (μ := μ)
    (measurable_id (α := ℝ))
  let S := ⋃ j : ℕ, ((fun t : ℝ ↦ -(j:ℝ)-t) ⁻¹' A ∪ (fun t : ℝ ↦ j+t) ⁻¹' A)
  have cs : S.Countable := Set.countable_iUnion fun j ↦
    (count.preimage (fun _ _ h ↦ sub_right_injective h)).union
      (count.preimage (fun _ _ h ↦ add_left_cancel h))
  have nh : ¬Set.Ioo (0:ℝ) (1/2) ⊆ S := by
    intro e
    have v := (cs.mono e).measure_zero volume
    rw [Real.volume_Ioo] at v
    norm_num at v
  obtain ⟨θ,hθ,out⟩ := Set.not_subset.mp nh
  have good {t : ℝ} (h : t ∉ A) : μ.real (Set.Ioi t) = tail μ t := by
    have nul : μ {t} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h)
    have e : Set.Ioi t = Set.Ici t \ {t} := by
      ext x
      simp only [Set.mem_Ioi,Set.mem_sdiff,Set.mem_Ici,Set.mem_singleton_iff]
      exact lt_iff_le_and_ne.trans (and_congr_right fun _ ↦ ne_comm)
    rw [e,measureReal_sdiff (μ := μ) (show ({t}:Set ℝ) ⊆ Set.Ici t by simp)
      (measurableSet_singleton _), measureReal_def (s := {t}),nul,ENNReal.toReal_zero,sub_zero]
    rfl
  exact ⟨θ,hθ.1,hθ.2,fun j ↦
    ⟨good fun h ↦ out (Set.mem_iUnion.mpr ⟨j, Or.inl h⟩),
      good fun h ↦ out (Set.mem_iUnion.mpr ⟨j,Or.inr h⟩)⟩⟩

theorem splitting (h : RDE μ K c) (hk : 2 ≤ K) (hc : 0 < c) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ SplitLaw μ K c θ := by
  obtain ⟨θ,hp,hu,good⟩ := choose_shift μ
  have k : (2:ℝ) ≤ K := by exact_mod_cast hk
  refine ⟨θ,hp,hu,h.1,fun _ hz ↦ one_child h hc hz,?_,?_,?_⟩
  · intro j hj hK
    have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have j2 : (j:ℝ)+1 ≤ K := by exact_mod_cast hK
    have v := positive h (z := j+θ) (by linarith) (by linarith) (by linarith)
    rw [neg_add, ← sub_eq_add_neg,(good j).1] at v
    dsimp only
    rw [v,Nat.cast_sub hj,Nat.cast_one,show (j:ℝ)+θ-1 = j-1+θ by ring,
      exp_sub,exp_log hc,exp_neg]
    ring
  · intro j hj hK
    have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have j2 : (j:ℝ)+1+1 ≤ K := by exact_mod_cast hK
    have v := negative h (z := -(j:ℝ)-θ) (by linarith) (by linarith) (by linarith)
    rw [show -(-(j:ℝ)-θ) = j+θ by ring,(good j).2] at v
    dsimp only
    rw [mul_div_cancel_left₀ _ hc.ne',v,Nat.cast_add,Nat.cast_one,show -(j:ℝ)-θ-1 = -(j+1:ℝ)-θ by ring]
  · have v := terminal h (z := -((K-1:ℕ):ℝ)-θ)
      (by rw [Nat.cast_sub (by omega : 1 ≤ K),Nat.cast_one]; linarith)
      (by rw [Nat.cast_sub (by omega : 1 ≤ K),Nat.cast_one]; linarith)
    rw [show -(-((K-1:ℕ):ℝ)-θ) = ((K-1:ℕ):ℝ)+θ by ring,(good (K-1)).2] at v
    rw [mul_div_cancel_left₀ _ hc.ne',v]

theorem boundsForRDE {l u : ℝ} (hl : 1 < l) (hu : l ≤ u) :
    ∃ A a : ℝ, 0 < a ∧ ∀ (K : ℕ) (c : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      2 ≤ K → l ≤ c → c ≤ u → RDE μ K c →
      Integrable (fun x : ℝ ↦ max x 0) μ ∧ (∫ x, max x 0 ∂μ) ≤ A ∧
        a ≤ μ.real (Set.Ioi (3/2)) := by
  obtain ⟨A,a,ha,hb⟩ := boundsAfterSplitting hl hu
  refine ⟨A,a,ha,?_⟩
  intro K c μ inst hk lc cu h
  obtain ⟨θ,ht,ht',he⟩ := splitting h hk (by linarith)
  exact hb K c θ μ hk lc cu ht ht' he

#print axioms boundsForRDE
end Marks
end LongCycles
