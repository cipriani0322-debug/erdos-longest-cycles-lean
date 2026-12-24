module
public import PoissonPass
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

theorem passing (hk : 2 ≤ K) (hu : Tendsto u atTop atTop) (cv : Tendsto ν atTop (𝓝 μ))
    {f : ℝ → ℝ} (cf : Continuous f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    {L : ℝ} (hl : ∀ x y, |f x - f y| ≤ L * |x-y|) (hp : 0 ≤ L) (d : ℕ) :
    Tendsto (fun n ↦ ∫ x, f (warm K (u n) x) ∂iid (ν n) d)
      atTop (𝓝 (∫ x, f (frozen K x) ∂iid μ d)) := by
  have h := test_iid cv (cf.comp (frozen_cont K d)) (fun _ ↦ hf _)
  have z := ((err_zero d).comp hu).const_mul L
  rw [mul_zero] at z
  have a := h.sub z
  have b := h.add z
  rw [sub_zero] at a
  rw [add_zero] at b
  have e (n : ℕ) :
      |(∫ x, f (warm K (u n) x) ∂iid (ν n) d) - (∫ x, f (frozen K x) ∂iid (ν n) d)| ≤
      L*err d (u n) := by
    rw [← integral_sub (f := fun x ↦ f (warm K (u n) x)) (g := fun x ↦ f (frozen K x))
      (integrable_unit (cf.comp (warm_cont K (u n) d)).measurable
      (fun _ ↦ hf _)) (integrable_unit (cf.comp (frozen_cont K d)).measurable (fun _ ↦ hf _))]
    apply le_trans abs_integral_le_integral_abs
    have it := (integrable_unit (μ := iid (ν n) d) (cf.comp (warm_cont K (u n) d)).measurable
      (fun _ ↦ hf _)).sub (integrable_unit (cf.comp (frozen_cont K d)).measurable
        (fun _ ↦ hf _))
    refine le_trans (integral_mono it.abs (integrable_const (L*err d (u n))) ?_) (by simp)
    intro x
    exact (hl _ _).trans (mul_le_mul_of_nonneg_left (approx_root hk (u n) x) hp)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le a b
    (fun n ↦ by dsimp; linarith [(abs_le.mp (e n)).1])
    (fun n ↦ by dsimp; linarith [(abs_le.mp (e n)).2])

theorem frozen_test (hk : 2 ≤ K) (hc : 0 ≤ c) (hu : Tendsto u atTop atTop)
    (cv : Tendsto ν atTop (𝓝 μ)) (law : ∀ n, Law K (u n) c (ν n))
    {f : ℝ → ℝ} (cf : Continuous f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    {L : ℝ} (hl : ∀ x y, |f x - f y| ≤ L * |x-y|) (hp : 0 ≤ L) :
    Mix c (fun d ↦ ∫ x, f (frozen K x) ∂iid μ d) (∫ x, f x ∂(μ : Measure ℝ)) :=
  dominated_mix hc (fun n ↦ law n f cf.measurable hf)
    (fun n d ↦ expect_unit (cf.comp (warm_cont K (u n) d)).measurable (fun _ ↦ hf _))
    (passing hk hu cv cf hf hl hp) (test_weak cv cf hf)


def clip (x : ℝ) := min 1 (max 0 x)
theorem clip_unit (x : ℝ) : clip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
theorem clip_lip (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
  simp only [clip,min_def,max_def,abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y),abs_nonneg (x-y)]

def ramp (t : ℝ) (m : ℕ) (x : ℝ) := clip (1+(m:ℝ)*(x-t))

theorem ramp_lip (t : ℝ) (m : ℕ) (x y : ℝ) :
    |ramp t m x - ramp t m y| ≤ (m:ℝ)*|x-y| := by
  apply le_trans (clip_lip _ _)
  rw [show 1+(m:ℝ)*(x-t)-(1+m*(y-t)) = m*(x-y) by ring,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]

theorem ramp_limit (t x : ℝ) : Tendsto (fun m ↦ ramp t m x) atTop
    (𝓝 ((Set.Ici t).indicator (1 : ℝ → ℝ) x)) := by
  by_cases h : t ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr h)]
    apply tendsto_const_nhds.congr'
    exact .of_forall fun m ↦ (min_eq_left (le_trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr h))) (le_max_right ..))).symm
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ici t from h)]
    apply tendsto_const_nhds.congr'
    have p : 0 < t-x := sub_pos.mpr (lt_of_not_ge h)
    filter_upwards [eventually_large (1/(t-x))] with m hm
    have a := (div_lt_iff₀ p).mp hm
    simp [ramp,clip,max_eq_left (by linarith : 1+(m:ℝ)*(x-t) ≤ 0)]

theorem limit_tail (hk : 2 ≤ K) (hc : 0 ≤ c) (hu : Tendsto u atTop atTop)
    (cv : Tendsto ν atTop (𝓝 μ)) (law : ∀ n, Law K (u n) c (ν n)) (t : ℝ) :
    Mix c (fun d ↦ ∫ x, (Set.Ici t).indicator (1 : ℝ → ℝ) (frozen K x) ∂iid μ d)
      (ErdosAudit.tail μ t) := by
  have cf (m : ℕ) : Continuous (ramp t m) := by unfold ramp clip; fun_prop
  have e (m : ℕ) := frozen_test hk hc hu cv law (cf m)
    (fun x ↦ clip_unit _) (ramp_lip t m) (Nat.cast_nonneg _)
  rw [ErdosAudit.tail,← integral_indicator_one measurableSet_Ici]
  exact dominated_mix hc e
    (fun m d ↦ expect_unit ((cf m).comp (frozen_cont K d)).measurable (fun _ ↦ clip_unit _))
    (fun d ↦ expectation_limit (fun m ↦ ((cf m).comp (frozen_cont K d)).measurable)
      (fun _ _ ↦ clip_unit _) (fun x ↦ ramp_limit t (frozen K x)))
    (expectation_limit (fun m ↦ (cf m).measurable) (fun _ _ ↦ clip_unit _) (ramp_limit t))

end Rec
end LongCycles
