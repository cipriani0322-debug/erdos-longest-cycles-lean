module
public import WeakRoot
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


variable {μ : Prob} {ν : ℕ → Prob} {u : ℕ → ℕ}

theorem iid_upper (hs : ∀ᵐ x ∂(μ : Measure ℝ), x ≤ (K:ℝ)) (d : ℕ) :
    ∀ᵐ x ∂iid μ d, ∀ i, x i ≤ (K:ℝ) := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin d ↦ (μ : Measure ℝ)) i).quasiMeasurePreserving.ae hs

theorem support_limit (hk : 2 ≤ K) (hc : 0 ≤ c) (hu : Tendsto u atTop atTop)
    (cv : Tendsto ν atTop (𝓝 μ)) (law : ∀ n, Law K (u n) c (ν n)) :
    ∀ᵐ x ∂(μ : Measure ℝ), -(K:ℝ) ≤ x ∧ x ≤ (K:ℝ) := by
  let f := fun x : ℝ ↦ clip (x-K)
  have cf : Continuous f := by unfold f clip; fun_prop
  have hp := frozen_test hk hc hu cv law cf (fun _ ↦ clip_unit _)
    (L := 1) (fun x y ↦ by
      simpa [f,sub_sub_sub_cancel_right] using clip_lip (x-K) (y-K)) zero_le_one
  have zz (d : ℕ) : (∫ x, f (frozen K x) ∂iid μ d) = 0 := by
    have h (x : Fin d → ℝ) : f (frozen K x) = 0 := by
      simp [f,clip,max_eq_left (sub_nonpos.mpr (frozen_le hk x))]
    simp_rw [h]
    exact integral_zero ..
  unfold Mix at hp
  simp only [zz,mul_zero] at hp
  have zero := hp.unique hasSum_zero
  have hs : ∀ᵐ x ∂(μ : Measure ℝ), x ≤ (K:ℝ) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ (clip_unit (x-K)).1)
      (integrable_unit cf.measurable (fun _ ↦ clip_unit _))).mp zero] with x hx
    by_contra! bad
    exact (lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr bad)) : 0 < f x).ne hx.symm
  have h := limit_tail hk hc hu cv law (-(K:ℝ))
  have one (d : ℕ) :
      (∫ x, (Set.Ici (-(K:ℝ))).indicator (1 : ℝ → ℝ) (frozen K x) ∂iid μ d) = 1 := by
    apply Eq.trans (b := ∫ _x, (1:ℝ) ∂iid μ d)
    · apply integral_congr_ae
      exact (iid_upper hs d).mono fun x hx ↦
        Set.indicator_of_mem (Set.mem_Ici.mpr (frozen_ge hk x hx)) _
    · simp
  unfold Mix at h
  simp only [one,mul_one] at h
  have prob := h.unique (poisson_sum c)
  have hn : (μ : Measure ℝ).real (Set.Ici (-(K:ℝ)))ᶜ = 0 := by
    rw [measureReal_compl measurableSet_Ici,probReal_univ]
    exact sub_eq_zero.mpr prob.symm
  have lo : ∀ᵐ x ∂(μ : Measure ℝ), -(K:ℝ) ≤ x :=
    (ENNReal.toReal_eq_zero_iff ((μ : Measure ℝ) _) |>.mp hn).resolve_right (measure_ne_top _ _)
  exact lo.and hs

theorem limit_equation {law : ℕ → Prob} (hk : 2 ≤ K) (hc : 0 ≤ c)
    (h : ∀ j, Law K j c (law j)) : LimitEquation K c law := by
  intro u μ hu cv
  have s := support_limit hk hc hu cv (fun n ↦ h (u n))
  refine ⟨s,fun t ↦ ?_⟩
  apply (limit_tail hk hc hu cv (fun n ↦ h (u n)) t).congr_fun
  intro d
  congr 1
  have m : MeasurableSet {x : Fin d → ℝ | t ≤ frozen K x} :=
    (frozen_cont K d).measurable measurableSet_Ici
  have e : {x : Fin d → ℝ | t ≤ frozen K x} =ᵐ[iid μ d] threshold K t d :=
    (iid_upper (s.mono fun _ hx ↦ hx.2) d).mono fun x hx ↦ propext (root_event hk x hx t)
  rw [← measureReal_congr e,← integral_indicator_one m]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by by_cases ht : t ≤ frozen K x <;> simp [Set.indicator,ht]

#print axioms limit_equation
end Rec
end LongCycles
