module
public import JointLimit
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


variable {i : ℕ} {μ : Prob} {u : ℕ → ℕ}

theorem cluster_support (hc : 0 ≤ c) (hu : Tendsto u atTop atTop)
    (cv : Tendsto (fun l ↦ marginal (par i j) hc (u l+1)) atTop (𝓝 μ)) :
    ∀ᵐ z ∂(μ.prod μ : Measure (ℝ × ℝ)), box (independent (i+2) j z) := by
  have o (z : Moments) : ‖overflow z.1‖ ≤ 1 := by
    apply norm_unit
    exact ⟨le_min zero_le_one (le_max_right ..),min_le_left ..⟩
  have h := bounded_limit hc hu cv (fun z ↦ overflow z.1)
    (overflow_cont.comp continuous_fst) o
  have zero (n) : (gadget i).test j n c (fun z ↦ overflow z.1) = 0 := by
    rw [test_congr i j n c (g := fun _ ↦ 0) (fun z hz ↦ by
      simp [overflow,max_eq_right (sub_nonpos.mpr hz.1.2)])]
    simp [Gadget.test,avg]
  simp_rw [zero] at h
  have a : ∀ᵐ x ∂(μ : Measure ℝ), unmatched (i+2) j x ≤ 2 :=
    overflow_zero (tendsto_nhds_unique h tendsto_const_nhds)
  rw [ProbabilityMeasure.toMeasure_prod]
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae a,
    measurePreserving_snd.quasiMeasurePreserving.ae a] with z hx hy
  have l (x) : 0 ≤ unmatched (i+2) j x := (exp_pos _).le
  exact ⟨⟨l _,hx⟩,⟨l _,hy⟩,mul_nonneg (l _) (l _),
    (mul_le_mul hx hy (l _) (by norm_num)).trans (by norm_num)⟩

theorem joint_cluster (hc : 0 ≤ c) (hu : Tendsto u atTop atTop)
    (cv : Tendsto (fun l ↦ marginal (par i j) hc (u l+1)) atTop (𝓝 μ)) :
    (gadget i).Joint j c μ := by
  intro f cf
  obtain ⟨C,hC⟩ := box_compact.exists_bound_of_continuousOn cf.continuousOn
  let B := |C|
  let g := fun z ↦ max (-B) (min B (f z))
  have cg : Continuous g := by unfold g; fun_prop
  have bg (z) : ‖g z‖ ≤ B := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left ..,max_le (neg_le_self (abs_nonneg _)) (min_le_left ..)⟩
  have e (z) (hz : box z) : g z = f z := by
    have b := (hC z hz).trans (le_abs_self C)
    rw [Real.norm_eq_abs,abs_le] at b
    exact (congrArg (max (-B)) (min_eq_right b.2)).trans (max_eq_right b.1)
  have h := bounded_limit hc hu cv g cg bg
  simp_rw [test_congr i j _ c e] at h
  have eq : expect (par i j) μ g = expect (par i j) μ f :=
    integral_congr_ae ((cluster_support hc hu cv).mono fun _ hz ↦ e _ hz)
  rwa [eq] at h
end Local
end LongCycles
