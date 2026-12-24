module
public import Extension
public import ZeroTemp
public import MessageBounds
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


/-- Remaining finite-temperature convergence statement. -/
def LocalTree : Prop := ∀ i j : ℕ, ∀ c : ℝ, 0 ≤ c →
  ∃ μ : Prob, (Matching.gadget i).Joint j c μ ∧ Law (i+2) j c μ

def model (h : LocalTree) : MatchingTree where
  gadget := Matching.gadget
  law := fun i j c ↦ if hc : 0 ≤ c then (h i j c hc).choose else ⟨Measure.dirac 0,inferInstance⟩
  joint := by
    intro i j c hc
    simp only [hc,↓reduceDIte]
    exact (h i j c hc).choose_spec.1
  degree := by
    intro i c hc
    have cp : 0 ≤ c := by linarith
    simp only [cp,↓reduceDIte]
    exact degree_of_law cp (fun j ↦ (h i j c cp).choose_spec.2)
  equation := by
    intro i c hc
    have cp : 0 ≤ c := by linarith
    simp only [cp,↓reduceDIte]
    exact limit_equation (by omega) cp (fun j ↦ (h i j c cp).choose_spec.2)

universe u
theorem of_local_tree (h : LocalTree) : Theorem12.{u} := theorem12_of_matching (model h)

#print axioms of_local_tree
end Rec
end LongCycles
