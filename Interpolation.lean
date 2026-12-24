module
public import Thermal
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

universe u
/-- Analytic inputs from sections 3--5. j indexes inverse temperature j+1.
No existence of this structure is asserted here. -/
structure Interpolation where
  f : ℕ → ℕ → ℝ → ℝ
  H : ℕ → ℕ → ℝ → ℝ
  approx : ∀ i c, 1 < c → Smoothing (fun n ↦ meanF i n c) (fun j ↦ f i j c)
  measurable : ∀ i j, Measurable (H i j)
  bound : ∀ i, ∃ M : ℝ, ∀ j c, 1 < c → |H i j c| ≤ M
  identity : ∀ i j a b, 1 < a → a ≤ b →
    (∫ c in Set.Icc a b, H i j c) = 2*(f i j b - f i j a)
  clusters : ∀ i c, 1 < c → Clusters (i+2) c (fun j ↦ H i j c)

theorem Interpolation.mean (q : Interpolation) : MeanLimits candidate :=
  fun i c hc ↦ (smoothing_limit (q.approx i c hc)).1

theorem Interpolation.slopes (q : Interpolation) : UniformSlopes candidate := by
  intro l u hl hu
  obtain ⟨A,p,hp,hb⟩ := ErdosAudit.boundsAfterSplitting hl hu
  refine ⟨3*p^2/2, max A (3*p^2/2), by positivity, le_max_right .., ?_⟩
  intro i a b hla hab hbu
  have ha := hl.trans_le hla
  have hh := ha.trans_le hab
  have fa := (smoothing_limit (q.approx i a ha)).2
  have fb := (smoothing_limit (q.approx i b hh)).2
  let y := 2*(candidate i b-candidate i a)
  have conv : Tendsto (fun j ↦ ∫ c in Set.Icc a b, q.H i j c) atTop (𝓝 y) := by
    simp_rw [fun j ↦ q.identity i j a b ha hab]
    exact (fb.sub fa).const_mul 2
  obtain ⟨M,hm⟩ := q.bound i
  have aux (c : ℝ) (hc : c ∈ Set.Icc a b) (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
      ∃ (v : ℕ → ℕ) (x : ℝ), Tendsto v atTop atTop ∧
      Tendsto (fun j ↦ q.H i (g (v j)) c) atTop (𝓝 x) ∧ 3*p^2 ≤ x ∧ x ≤ 2*A := by
    obtain ⟨v,μ,inst,θ,hv,h1,h2,law,cv⟩ := q.clusters i c (ha.trans_le hc.1) g hg
    obtain ⟨hi,hm',hp'⟩ := hb (i+2) c θ μ (by omega) (hla.trans hc.1)
      (hc.2.trans hbu) h1 h2 law
    exact ⟨v,incrementValue μ,hv,cv,two_copy hp hi hm' hp'⟩
  have upper : y ≤ (b-a)*(2*A) := by
    apply integrated_upper hab (q.H i) (q.measurable i)
      (fun j c hc ↦ hm j c (ha.trans_le hc.1)) conv
    intro c hc
    apply force_zero
    intro g hg
    obtain ⟨v,x,hv,cv,_,h2⟩ := aux c hc g hg
    refine ⟨v,hv,?_⟩
    have e := (cv.sub_const (2*A)).max (tendsto_const_nhds (x := (0:ℝ)))
    rwa [max_eq_right (sub_nonpos.mpr h2)] at e
  have lower : -y ≤ (b-a)*(-(3*p^2)) := by
    have neg : Tendsto (fun j ↦ ∫ c in Set.Icc a b, -q.H i j c) atTop (𝓝 (-y)) := by
      simp_rw [integral_neg]
      exact conv.neg
    apply integrated_upper hab (fun j c ↦ -q.H i j c) (fun j ↦ (q.measurable i j).neg)
      (M := M) (fun j c hc ↦ by rw [abs_neg]; exact hm j c (ha.trans_le hc.1)) neg
    intro c hc
    apply force_zero
    intro g hg
    obtain ⟨v,x,hv,cv,h1,_⟩ := aux c hc g hg
    refine ⟨v,hv,?_⟩
    have e := (cv.neg.sub_const (-(3*p^2))).max (tendsto_const_nhds (x := (0:ℝ)))
    rwa [max_eq_right (show -x - -(3*p^2) ≤ 0 by linarith)] at e
  unfold y at upper lower
  constructor
  · linarith
  · exact le_trans (by linarith : candidate i b - candidate i a ≤ A*(b-a))
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sub_nonneg.mpr hab))

/-- The outstanding work is to construct the interpolation and to prove joining. -/
theorem from_interpolation (q : Interpolation) (j : Joining candidate) : Theorem12.{u} :=
  from_frontier q.mean q.slopes j

#print axioms from_interpolation
end LongCycles
