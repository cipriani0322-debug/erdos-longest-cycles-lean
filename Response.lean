module
public import Russo
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

open scoped Classical
variable {n : ℕ} {B : ℝ}

theorem response_bound {c : ℝ} (hc : 0 ≤ c) (hn : c < n) {Y : Graph n → ℝ}
    (hb : 0 ≤ B) (h : BoundedChange Y B) : |response Y c| ≤ B := by
  have np := hc.trans_lt hn
  have one (e : Edge n) : |polynomialAvg (Finset.univ.erase e) (diffAt e Y) (c/n)| ≤ B := by
    have eq := avg_sum (density n c) (Finset.univ.erase e) (diffAt e Y)
    rw [density_val hc hn] at eq
    unfold polynomialAvg
    rw [← eq, avg]
    apply le_trans (abs_integral_le_integral_abs)
    apply le_trans (integral_mono (Integrable.of_finite) (integrable_const B)
      (show (fun G ↦ |diffAt e Y G|) ≤ (fun _ ↦ B) from h e))
    simp
  have total : |variation Finset.univ Y (c/n)| ≤ (n:ℝ)*(n-1)/2*B := by
    unfold variation
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans (Finset.sum_le_sum fun e _ ↦ one e)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Sym2.card_diagSet_compl,
      Fintype.card_fin,Nat.cast_choose_two]
  unfold response
  rw [abs_mul,abs_div,abs_mul,abs_div,abs_of_pos np,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (b := 2*((n:ℝ)*(n-1)/2*B*(1/n)/n))
  · gcongr
  · field_simp
    linarith

variable {Y : ∀ n : ℕ, Graph n → ℝ} {H : ℝ → ℝ}

theorem response_limit (hb : 0 ≤ B) (h : ∀ n, BoundedChange (Y n) B)
    (cv : ∀ c : ℝ, 0 ≤ c → Tendsto (fun n ↦ response (Y n) c) atTop (𝓝 (H c)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun n ↦ 2*(normalized (Y n) b - normalized (Y n) a)) atTop
      (𝓝 (∫ c in Set.Icc a b, H c)) := by
  have ev : ∀ᵐ c ∂volume.restrict (Set.Icc a b), c ∈ Set.Icc a b :=
    ae_restrict_mem measurableSet_Icc
  have lim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Icc a b)) (l := atTop) (F := fun n ↦ response (Y n))
    (f := H) (fun _ ↦ B)
    (.of_forall fun n ↦ (continuous_response (Y n)).aestronglyMeasurable)
    ((eventually_large b).mono fun n hn ↦ ev.mono fun c hc ↦ by
      rw [Real.norm_eq_abs]
      exact response_bound (ha.trans hc.1) (hc.2.trans_lt hn) hb (h n))
    (integrable_const _) (ev.mono fun c hc ↦ cv c (ha.trans hc.1))
  exact lim.congr' ((eventually_large b).mono fun n hn ↦ integrated_response ha hab hn _)


/-- Fixed inverse temperature. An anchor at the empty graph and pointwise
convergence of the mean edge response imply existence of the pressure. -/
theorem pressure_limit (hb : 0 ≤ B) (h : ∀ n, BoundedChange (Y n) B)
    (cv : ∀ c : ℝ, 0 ≤ c → Tendsto (fun n ↦ response (Y n) c) atTop (𝓝 (H c)))
    {x : ℝ} (base : Tendsto (fun n ↦ normalized (Y n) 0) atTop (𝓝 x))
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n ↦ normalized (Y n) c) atTop
      (𝓝 (x + (∫ t in Set.Icc 0 c, H t)/2)) := by
  have cv' := response_limit hb h cv le_rfl hc
  refine (base.add (cv'.div_const 2)).congr' (.of_forall fun n ↦ ?_)
  dsimp
  ring

structure EdgeModel where
  Y : ℕ → ℕ → ∀ n, Graph n → ℝ
  H : ℕ → ℕ → ℝ → ℝ
  x : ℕ → ℕ → ℝ
  edit : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ j n, BoundedChange (Y i j n) B
  anchor : ∀ i j, Tendsto (fun n ↦ normalized (Y i j n) 0) atTop (𝓝 (x i j))
  error : ∀ i c, 1 < c → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ j, ∀ᶠ n in atTop, |normalized (Y i j n) c - meanF i n c| ≤ e j
  local_limit : ∀ i j c, 0 ≤ c →
    Tendsto (fun n ↦ response (Y i j n) c) atTop (𝓝 (H i j c))
  zero_temp : ∀ i c, 1 < c → Clusters (i+2) c (fun j ↦ H i j c)

namespace EdgeModel
variable (w : EdgeModel)

def pressure (i j : ℕ) (c : ℝ) := w.x i j + (∫ t in Set.Icc 0 c, w.H i j t)/2

theorem limit (i j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n ↦ normalized (w.Y i j n) c) atTop (𝓝 (w.pressure i j c)) := by
  obtain ⟨_,hb,h⟩ := w.edit i
  exact pressure_limit hb (h j) (w.local_limit i j) (w.anchor i j) hc

def interpolate : Interpolation where
  f := w.pressure
  H := fun i j c ↦ w.H i j (max c 0)
  approx := by
    intro i c hc
    obtain ⟨e,he,err⟩ := w.error i c hc
    exact ⟨e,fun j n ↦ normalized (w.Y i j n) c,he,
      fun j ↦ ⟨w.limit i j (by linarith),err j⟩⟩
  measurable := by
    intro i j
    apply measurable_of_tendsto_metrizable (f := fun n c ↦ response (w.Y i j n) (max c 0))
    · intro n
      exact (continuous_response _).measurable.comp (measurable_id.max measurable_const)
    · exact tendsto_pi_nhds.mpr fun c ↦ w.local_limit i j _ (le_max_right ..)
  bound := by
    intro i
    obtain ⟨B,hb,h⟩ := w.edit i
    refine ⟨B,fun j c _ ↦ le_of_tendsto (w.local_limit i j _ (le_max_right c 0)).abs ?_⟩
    filter_upwards [eventually_large (max c 0)] with n hn
    exact response_bound (le_max_right ..) hn hb (h j n)
  identity := by
    intro i j a b ha hab
    obtain ⟨B,hb,h⟩ := w.edit i
    have ap : 0 ≤ a := by linarith
    have eq := tendsto_nhds_unique (response_limit hb (h j) (w.local_limit i j) ap hab)
      (((w.limit i j (ap.trans hab)).sub (w.limit i j ap)).const_mul 2)
    refine Eq.trans ?_ eq
    apply setIntegral_congr_fun measurableSet_Icc
    intro c hc
    simp only [max_eq_left (ap.trans hc.1)]
  clusters := by
    intro i c hc
    rw [max_eq_left (by linarith : 0 ≤ c)]
    exact w.zero_temp i c hc

end EdgeModel
end LongCycles
