module
public import Root
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

open scoped Classical
namespace Gadget
variable {i : ℕ} (w : Gadget i)

/-- A uniform choice of the two roots. The mutual edge is left out of the sample. -/
def test (j n : ℕ) (c : ℝ) (f : Moments → ℝ) : ℝ :=
  (∑ e : Edge n, avg (density n c) (Finset.univ.erase e) (fun G ↦ f (w.U j e G))) /
    (n.choose 2:ℝ)

/-- Joint convergence (4.3) tested on the compact box of possible moments. -/
def Joint (j : ℕ) (c : ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ f : Moments → ℝ, Continuous f →
    Tendsto (fun n ↦ w.test j n c f) atTop
      (𝓝 (∫ z, f (independent (i+2) j z) ∂(μ.prod μ : Measure (ℝ × ℝ))))

theorem test_eq {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hn : c < n) (j : ℕ) :
    w.test j n c (value (i+2) j) =
      variation Finset.univ (freeEnergy w.s j n) (c/n) / (n.choose 2:ℝ) := by
  unfold test variation
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [avg_sum,density_val hc hn,polynomialAvg]
  apply Finset.sum_congr rfl
  intro T ht
  have he : e ∉ (T : Set (Edge n)) := fun h ↦
    Finset.notMem_erase e _ (Finset.mem_powerset.mp ht h)
  rw [w.increment_eq j e T he]

theorem response_of_joint {j : ℕ} {c : ℝ} {μ : ProbabilityMeasure ℝ}
    (hc : 0 ≤ c) (h : w.Joint j c μ) :
    Tendsto (fun n ↦ response (freeEnergy w.s j n) c) atTop (𝓝 (heat (i+2) j μ)) := by
  have cv := h (value (i+2) j) (value_continuous _ _)
  simp_rw [at_product] at cv
  have a : Tendsto (fun n : ℕ ↦ 1-1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1 |>.const_sub 1
  have b := a.mul cv
  rw [one_mul] at b
  apply b.congr'
  filter_upwards [eventually_large c,eventually_large 1] with n hn hn1
  rw [w.test_eq hc hn,Nat.cast_choose_two,response]
  have np := hc.trans_lt hn
  have nm : 0 < (n:ℝ)-1 := by linarith
  field_simp

theorem root_of_joint {j : ℕ} {c : ℝ} {μ : ProbabilityMeasure ℝ}
    (h : w.Joint j c μ) :
    ∀ᵐ x ∂(μ : Measure ℝ), unmatched (i+2) j x ≤ 2 := by
  have cv := h (fun z ↦ overflow z.1) (overflow_cont.comp continuous_fst)
  apply overflow_zero
  apply tendsto_nhds_unique cv
  have eq (n : ℕ) : w.test j n c (fun z ↦ overflow z.1) = 0 := by
    unfold test
    rw [Finset.sum_eq_zero,zero_div]
    intro e _
    rw [avg_sum]
    apply Finset.sum_eq_zero
    intro T ht
    have he : e ∉ (T : Set (Edge n)) := fun h ↦
      Finset.notMem_erase e _ (Finset.mem_powerset.mp ht h)
    have bound := (w.bounded j n e T he).1.2
    simp [overflow,max_eq_right (sub_nonpos.mpr bound)]
  simp_rw [eq]
  exact tendsto_const_nhds

end Gadget

/-- Required objects in the matching proof of Theorem 1.2. -/
structure MatchingTree where
  gadget : ∀ i, Gadget i
  law : ℕ → ℕ → ℝ → ProbabilityMeasure ℝ
  joint : ∀ i j c, 0 ≤ c → (gadget i).Joint j c (law i j c)
  degree : ∀ i c, 1 < c → DegreeControl (i+2) c (fun j ↦ law i j c)
  equation : ∀ i c, 1 < c → LimitEquation (i+2) c (fun j ↦ law i j c)

def MatchingTree.toModel (w : MatchingTree) : TreeModel where
  graph := fun i ↦ (w.gadget i).ensemble
  law := w.law
  local_response := fun i j c hc ↦ (w.gadget i).response_of_joint hc (w.joint i j c hc)
  degree := w.degree
  upper := by
    intro i j c hc
    filter_upwards [(w.gadget i).root_of_joint (w.joint i j c (by linarith))] with x hx
    unfold unmatched at hx
    have h := (add_one_le_exp _).trans hx
    have bp : 1 ≤ temp j := by unfold temp; simp
    by_contra! e
    nlinarith
  equation := w.equation

universe u
theorem theorem12_of_matching (w : MatchingTree) : Theorem12.{u} :=
  theorem12_of_model w.toModel

#print axioms theorem12_of_matching
end LongCycles
