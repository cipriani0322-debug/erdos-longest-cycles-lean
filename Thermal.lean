module
public import Frontier
public import ErdosAudit
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

/-- Limit candidate at fixed K; its uses below come with proofs of convergence. -/
def candidate (i : ℕ) (c : ℝ) : ℝ := limUnder atTop (fun n ↦ meanF i n c)

/-- For a fixed K and c, f b is the infinite-size value at inverse temperature b+1.
The error bound is uniform in n outside a finite prefix (which can depend on b). -/
def Smoothing (g f : ℕ → ℝ) : Prop :=
  ∃ (e : ℕ → ℝ) (q : ℕ → ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ b : ℕ, Tendsto (q b) atTop (𝓝 (f b)) ∧
      ∀ᶠ n in atTop, |q b n - g n| ≤ e b

theorem smoothing_limit {g f : ℕ → ℝ} (h : Smoothing g f) :
    Tendsto g atTop (𝓝 (limUnder atTop g)) ∧
    Tendsto f atTop (𝓝 (limUnder atTop g)) := by
  obtain ⟨e,q,he,hq⟩ := h
  have cg : CauchySeq g := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨b,hb⟩ := (he.eventually_lt_const (show 0 < ε/4 by positivity)).exists
    obtain ⟨N,hN⟩ := eventually_atTop.1 (((hq b).2).and
      (Metric.tendsto_nhds.mp (hq b).1 (ε/4) (by positivity)))
    refine ⟨N,?_⟩
    intro m hm n hn
    have a := hN m hm
    have b' := hN n hn
    rw [Real.dist_eq, abs_lt]
    simp only [Real.dist_eq, abs_lt, abs_le] at a b'
    constructor <;> linarith
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cg
  rw [hx.limUnder_eq]
  refine ⟨hx, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [he.eventually_lt_const hε] with b hb
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (le_of_tendsto (((hq b).1.sub hx).abs) (hq b).2) hb

/-- Independent-copy expectation of the limiting positive part. -/
def incrementValue (μ : Measure ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, max (z.1+z.2) 0 ∂μ.prod μ


theorem two_copy {μ : Measure ℝ} [IsProbabilityMeasure μ] {a A : ℝ}
    (ha : 0 < a) (hi : Integrable (fun x : ℝ ↦ max x 0) μ)
    (hm : (∫ x, max x 0 ∂μ) ≤ A) (hp : a ≤ μ.real (Set.Ioi (3/2))) :
    3*a^2 ≤ incrementValue μ ∧ incrementValue μ ≤ 2*A := by
  let S : Set ℝ := Set.Ioi (3/2)
  let B := S ×ˢ S
  have ms : MeasurableSet S := measurableSet_Ioi
  have mb : MeasurableSet B := ms.prod ms
  let Y := fun z : ℝ × ℝ ↦ max (z.1+z.2) 0
  let U := fun z : ℝ × ℝ ↦ max z.1 0 + max z.2 0
  have ub : Y ≤ U := by
    intro z
    unfold Y U
    apply max_le
    · exact add_le_add (le_max_left ..) (le_max_left ..)
    · exact add_nonneg (le_max_right ..) (le_max_right ..)
  have intU : Integrable U (μ.prod μ) := (hi.comp_fst μ).add (hi.comp_snd μ)
  have intY : Integrable Y (μ.prod μ) := intU.mono_nonneg (by unfold Y; fun_prop)
    (.of_forall fun z ↦ le_max_right ..) (.of_forall ub)
  constructor
  · have low : B.indicator (fun _ ↦ (3:ℝ)) ≤ Y := by
      intro z
      by_cases h : z ∈ B
      · rw [Set.indicator_of_mem h]
        have x : 3/2 < z.1 := h.1
        have y : 3/2 < z.2 := h.2
        exact le_trans (by linarith : 3 ≤ z.1+z.2) (le_max_left ..)
      · rw [Set.indicator_of_notMem h]
        exact le_max_right ..
    apply le_trans _ (integral_mono ((integrable_const (3:ℝ)).indicator mb) intY low)
    rw [integral_indicator_const _ mb, smul_eq_mul, measureReal_def, Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def, ← sq, mul_comm _ (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hp _) (by norm_num)
  · apply le_trans (integral_mono intY intU ub)
    have first : (∫ z : ℝ × ℝ, max z.1 0 ∂μ.prod μ) = ∫ x, max x 0 ∂μ := by
      rw [← integral_map (μ := μ.prod μ) measurable_fst.aemeasurable
        (f := fun x : ℝ ↦ max x 0) (by fun_prop), measurePreserving_fst.map_eq]
    have second : (∫ z : ℝ × ℝ, max z.2 0 ∂μ.prod μ) = ∫ x, max x 0 ∂μ := by
      rw [← integral_map (μ := μ.prod μ) measurable_snd.aemeasurable
        (f := fun x : ℝ ↦ max x 0) (by fun_prop), measurePreserving_snd.map_eq]
    unfold U
    rw [integral_add (hi.comp_fst μ) (hi.comp_snd μ), first, second]
    linarith

/-- A sufficient subsequence input for each single parameter. -/
def Clusters (K : ℕ) (c : ℝ) (H : ℕ → ℝ) : Prop :=
  ∀ g : ℕ → ℕ, Tendsto g atTop atTop →
    ∃ (v : ℕ → ℕ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (θ : ℝ),
      Tendsto v atTop atTop ∧ 0 < θ ∧ θ < 1/2 ∧ ErdosAudit.SplitLaw μ K c θ ∧
      Tendsto (fun n ↦ H (g (v n))) atTop (𝓝 (incrementValue μ))

/-- Every subsequence having a sublimit in the prescribed interval suffices. -/
theorem force_zero {g : ℕ → ℝ} (h : ∀ seq : ℕ → ℕ, Tendsto seq atTop atTop →
    ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧
      Tendsto (fun j ↦ g (seq (v j))) atTop (𝓝 0)) : Tendsto g atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra bad
  obtain ⟨seq,hs⟩ := Classical.axiomOfChoice (frequently_atTop.mp (not_eventually.mp bad))
  obtain ⟨v,_,hv⟩ := h seq (tendsto_atTop_mono (fun j ↦ (hs j).1) tendsto_id)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hv ε he).exists
  exact (hs (v n)).2 hn


/-- One side of the Fatou step, proved via the positive part and dominated convergence. -/
theorem integrated_upper {a b U M y : ℝ} (hab : a ≤ b) (H : ℕ → ℝ → ℝ)
    (hm : ∀ j, Measurable (H j)) (hb : ∀ j c, c ∈ Set.Icc a b → |H j c| ≤ M)
    (hl : Tendsto (fun j ↦ ∫ c in Set.Icc a b, H j c) atTop (𝓝 y))
    (hp : ∀ c ∈ Set.Icc a b, Tendsto (fun j ↦ max (H j c-U) 0) atTop (𝓝 0)) :
    y ≤ (b-a)*U := by
  let μ := volume.restrict (Set.Icc a b)
  let Y := fun j c ↦ max (H j c - U) 0
  have meas (j : ℕ) : AEStronglyMeasurable (Y j) μ :=
    (((hm j).sub measurable_const).max measurable_const).aestronglyMeasurable
  have ev : ∀ᵐ c ∂μ, c ∈ Set.Icc a b := ae_restrict_mem measurableSet_Icc
  have bound (j : ℕ) : ∀ᵐ c ∂μ, ‖Y j c‖ ≤ M + |U| := by
    filter_upwards [ev] with c hc
    unfold Y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right ..)]
    have h := hb j c hc
    exact max_le (by linarith [le_abs_self (H j c), neg_le_abs U])
      (by linarith [abs_nonneg (H j c), abs_nonneg U])
  have hi (j : ℕ) : Integrable (H j) μ := by
    apply (integrable_const M).mono' (hm j).aestronglyMeasurable
    exact ev.mono fun c hc ↦ by rw [Real.norm_eq_abs]; exact hb j c hc
  have hc : Integrable (fun _ ↦ M+|U|) μ := integrable_const _
  have conv := tendsto_integral_of_dominated_convergence (μ := μ) (F := Y)
    (f := fun _ ↦ (0:ℝ)) _ meas hc bound (ev.mono hp)
  rw [integral_zero] at conv
  have diff : Tendsto (fun j ↦ ∫ c, H j c - U ∂μ) atTop (𝓝 (y-(b-a)*U)) := by
    have e (j : ℕ) : (∫ c, H j c - U ∂μ) = (∫ c in Set.Icc a b, H j c) - (b-a)*U := by
      rw [integral_sub (hi j) (integrable_const U)]
      unfold μ
      rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
    simp_rw [e]
    exact hl.sub_const _
  apply sub_nonpos.mp
  exact le_of_tendsto_of_tendsto diff conv (.of_forall fun j ↦
    integral_mono ((hi j).sub (integrable_const U)) (hc.mono' (meas j) (bound j))
      (fun c ↦ le_max_left _ _))

