module
public import Average
public import PairLaw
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

theorem lower_limit (hc : 0 ≤ c)
    (hu : Tendsto u atTop atTop)
    (cv : Tendsto (fun l ↦ marginal (par i j) hc (u l+1)) atTop (𝓝 μ))
    (f : Moments → ℝ) (cf : Continuous f) {B : ℝ} (hf : ∀ z, ‖f z‖ ≤ B)
    (a : ℝ) (ha : a < expect (par i j) μ f) :
    ∀ᶠ n in atTop, a < (gadget i).test j n c f := by
  let p := par i j
  obtain ⟨ε,ep,le⟩ : ∃ ε : ℝ, 0 < ε ∧ a+ε < expect p μ f :=
    ⟨(expect p μ f-a)/2,by change a < expect p μ f at ha; linarith,
      by change a < expect p μ f at ha; linarith⟩
  obtain ⟨δ,dp,small⟩ := Metric.uniformContinuousOn_iff.mp
    (box_compact.uniformContinuousOn_of_continuous cf.continuousOn) ε ep
  have err : Tendsto (fun l ↦ 8*ratioErr p (u l)) atTop (𝓝 0) := by
    simpa using ((ratio_tends p).comp hu).const_mul 8
  have lim := expect_cont p cv f cf hf
  obtain ⟨l,hl,dl⟩ := ((lim.eventually_const_lt le).and (err.eventually_lt_const dp)).exists
  let r := u l+1
  let g := fun z ↦ f z + B
  have cg : Continuous g := cf.add continuous_const
  have low (z : Moments) : 0 ≤ g z := by
    have := hf z
    rw [Real.norm_eq_abs,abs_le] at this
    unfold g
    linarith
  have bg (z : Moments) : ‖g z‖ ≤ B+‖B‖ :=
    (norm_add_le ..).trans (add_le_add (hf z) le_rfl)
  let ν := marginal p hc r
  have eq : expect p ν g = expect p ν f + B := by
    have it : Integrable (fun z ↦ f (independent p.K p.j z)) (ν.prod ν : Measure (ℝ × ℝ)) :=
      (integrable_const B).mono' (cf.comp (indep_cont _ _)).aestronglyMeasurable
        (.of_forall fun z ↦ hf _)
    unfold expect g
    rw [integral_add it (integrable_const _)]
    simp
  have hg : a+(B+ε) < ∑' z : Pair r, probW c z*g (prediction p z) := by
    rw [← pair_sum_eq p hc r g cg bg,eq]
    change a+ε < expect p ν f at hl
    linarith
  obtain ⟨U,hU⟩ : ∃ U : Finset (Pair r),
      a+(B+ε) < ∑ z ∈ U, probW c z*g (prediction p z) := by
    by_contra! no
    exact hg.not_ge (tsum_le_of_sum_le' (by simpa using no ∅) no)
  have h := finite_lower (i := i) (j := j) hc U (fun z ↦ f z+(B+ε))
    (fun z _ ↦ by have := low z; unfold g at this; linarith)
    (fun z ↦ g (prediction p z)) (fun _ ↦ low _) (by
      intro n e G z hz
      have hdist := Forest.dist_le hz z.1.level z.2.level i j
      have lt := small (moments i j e G) (box_moments ..)
        (prediction p z) (pred_box ..) (hdist.trans_lt dl)
      rw [Real.dist_eq,abs_lt] at lt
      unfold g
      linarith) hU
  filter_upwards [h,eventually_ge_atTop 2] with n hn hn'
  rw [test_add i j hn'] at hn
  exact lt_of_add_lt_add_right hn

theorem bounded_limit (hc : 0 ≤ c) (hu : Tendsto u atTop atTop)
    (cv : Tendsto (fun l ↦ marginal (par i j) hc (u l+1)) atTop (𝓝 μ))
    (f : Moments → ℝ) (cf : Continuous f) {B : ℝ} (hf : ∀ z, ‖f z‖ ≤ B) :
    Tendsto (fun n ↦ (gadget i).test j n c f) atTop (𝓝 (expect (par i j) μ f)) := by
  refine tendsto_order.mpr ⟨lower_limit hc hu cv f cf hf,?_⟩
  intro a ha
  have g := lower_limit hc hu cv (fun z ↦ -f z) cf.neg
    (B := B) (fun z ↦ by simpa using hf z) (-a)
  simpa only [test_neg,expect,integral_neg,neg_lt_neg_iff] using
    g (by simpa [expect,integral_neg] using ha)
end Local
end LongCycles
