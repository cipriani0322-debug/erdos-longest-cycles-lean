module
public import Large
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

universe u

/-- Continuity at every supercritical parameter using the compact-interval bounds. -/
theorem Slopes.cont {φ : ℝ → ℝ} (s : Slopes φ) {c : ℝ} (hc : 1 < c) :
    ContinuousAt φ c := by
  obtain ⟨d,D,hd,hdD,h⟩ := s ((1+c)/2) (c+1) (by linarith) (by linarith)
  have hD := hd.trans_le hdD
  apply Metric.continuousAt_iff.mpr
  intro ε he
  have cpos : 0 < c-1 := by linarith
  refine ⟨min ((c-1)/2) (min 1 (ε/D)), by positivity, ?_⟩
  intro y hy
  rw [Real.dist_eq, abs_lt] at hy
  rw [Real.dist_eq, abs_lt]
  have hh := min_le_left ((c-1)/2) (min 1 (ε/D))
  have hm := min_le_right ((c-1)/2) (min 1 (ε/D))
  have h1 := hm.trans (min_le_left _ _)
  have h2 := hm.trans (min_le_right _ _)
  rcases le_total y c with e | e
  · have a := h y c (by linarith) e (by linarith)
    have b := (lt_div_iff₀ hD).mp (show c-y < ε/D by linarith)
    constructor <;> nlinarith [mul_nonneg hd.le (sub_nonneg.mpr e)]
  · have a := h c y (by linarith) e (by linarith)
    have b := (lt_div_iff₀ hD).mp (show y-c < ε/D by linarith)
    constructor <;> nlinarith [mul_nonneg hd.le (sub_nonneg.mpr e)]

def extend (φ : ℝ → ℝ) (c : ℝ) := if 1 < c then φ c else 0

theorem extend_slopes {φ : ℝ → ℝ} (s : Slopes φ) : Slopes (extend φ) := by
  intro l u hl hu
  obtain ⟨d,D,hd,hdD,h⟩ := s l u hl hu
  refine ⟨d,D,hd,hdD,?_⟩
  intro a b ha hab hb
  simpa only [extend, ite_eq_left (hl.trans_le ha), ite_eq_left ((hl.trans_le ha).trans_le hab)]
    using h a b ha hab hb


/-- Profile properties, including the two endpoints, from the finite deviation bounds. -/
theorem profile_of_tails {φ : ℝ → ℝ} (s : Slopes φ)
    (tails : ∀ c, 1 < c → TailControl c (φ c)) : Profile (extend φ) := by
  have range (c : ℝ) (_ : 0 ≤ c) : 0 ≤ extend φ c ∧ extend φ c < 1 := by
    unfold extend
    split
    · rename_i hc
      obtain ⟨d,D,hd,_,h⟩ := s c (c+1) hc (by linarith)
      have h1 := (h c (c+1) le_rfl (by linarith) le_rfl).1
      exact ⟨(tails c hc).range.1, by linarith [(tails (c+1) (by linarith)).range.2]⟩
    · norm_num
  refine ⟨?_, range, ?_, ?_, extend_slopes s⟩
  · intro c _
    apply ContinuousAt.continuousWithinAt
    by_cases hc : 1 < c
    · exact (extend_slopes s).cont hc
    apply Metric.continuousAt_iff.mpr
    intro ε he
    let t := min 1 (ε/3)
    have ht : 0 < t := by unfold t; positivity
    have hε : 2*t < ε := by linarith [show t ≤ ε/3 from min_le_right ..]
    refine ⟨t^2/8, by positivity, ?_⟩
    intro y hy
    rw [Real.dist_eq, abs_lt] at hy
    rw [Real.dist_eq, extend, extend, ite_eq_right hc, sub_zero]
    split
    · rename_i h
      rw [abs_of_nonneg (tails y h).range.1]
      exact ((tails y h).near (by linarith) ht (min_le_left ..) (by linarith)).trans hε
    · simpa using he
  · intro c _ hc
    exact ite_eq_right (not_lt.mpr hc)
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    let t := min (1/16) (ε/8)
    have ht : 0 < t := by unfold t; positivity
    have h8 : t < 1/8 := by linarith [show t ≤ 1/16 from min_le_left ..]
    have hε : 6*t < ε := by linarith [show t ≤ ε/8 from min_le_right ..]
    filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (5/t^2)] with c hc hk
    have low := (tails c hc).large ht h8 (by linarith)
      ((div_lt_iff₀ (by positivity)).mp hk)
    rw [Real.dist_eq, extend, ite_eq_left hc, abs_lt]
    constructor <;> linarith [(tails c hc).range.2]

/-- Reduction, not an unconditional proof. The hypotheses concern only c > 1 in G(n,c/n). -/
theorem reduce_to_supercritical (φ : ℝ → ℝ) (s : Slopes φ)
    (tails : ∀ c, 1 < c → TailControl c (φ c)) : Theorem12.{u} := by
  refine ⟨extend φ, profile_of_tails s tails, ?_⟩
  intro c hc
  by_cases h : 1 < c
  · rw [extend, ite_eq_left h]
    exact ⟨(tails c h).binomial, (tails c h).uniform hc⟩
  rw [extend, ite_eq_right h]
  exact subcritical hc (le_of_not_gt h)

#print axioms subcritical
#print axioms fixed_uniform
#print axioms reduce_to_supercritical
end LongCycles
