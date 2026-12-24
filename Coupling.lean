module
public import Statement
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

universe u
/-- Deviations summable with the polynomial cost of conditioning already included. -/
def TailControl (c x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦
    ((n.choose 2 : ℝ) + 1) * (bin n c).real (Bad n x ε)

theorem conv_of_summable (ν : ∀ n, Measure (Graph n)) (x : ℝ)
    (hs : ∀ ε : ℝ, 0 < ε → Summable fun n ↦ (ν n).real (Bad n x ε)) :
    Both.{u} ν x := by
  intro Ω _ μ _ X hm law
  have hbc (ε : ℝ) (he : 0 < ε) :
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, dist (obs (X n ω)) (x,x) < ε := by
    let E := fun n ↦ X n ⁻¹' Bad n x ε
    have hs' : Summable (fun n ↦ μ.real (E n)) := by
      apply Summable.of_norm_bounded_eventually (hs ε he)
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [law] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← hn,
          measureReal_def, measureReal_def, Measure.map_apply (hm n)
            (Set.toFinite _).measurableSet]
    have hf : (∑' n, μ (E n)) ≠ ∞ := by
      have hs'' : Summable fun n ↦ (μ (E n)).toNNReal := by
        rw [← NNReal.summable_coe]
        exact hs'
      have := ENNReal.tsum_coe_ne_top_iff_summable.mpr hs''
      simpa only [ENNReal.coe_toNNReal (measure_ne_top μ _)] using this
    exact (ae_eventually_notMem hf).mono fun ω hω ↦
      hω.mono fun _ hn ↦ lt_of_not_ge hn
  have almost : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ obs (X n ω)) atTop (𝓝 (x,x)) := by
    have all := ae_all_iff.mpr (fun k : ℕ ↦ hbc (1 / ((k:ℝ)+1)) (by positivity))
    filter_upwards [all] with ω hω
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
    exact (hω k).mono fun _ hn ↦ lt_trans hn hk
  refine ⟨tendstoInMeasure_of_tendsto_ae ?_ almost, almost⟩
  intro n
  have g : Measurable (@obs n) := measurable_of_countable _
  exact (g.comp (hm n)).aestronglyMeasurable

theorem TailControl.binomial {c x : ℝ} (h : TailControl c x) :
    Both.{u} (fun n ↦ bin n c) x := by
  apply conv_of_summable
  intro ε he
  apply Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) _ (h ε he)
  intro n
  exact le_mul_of_one_le_left measureReal_nonneg (by simp)

end LongCycles
