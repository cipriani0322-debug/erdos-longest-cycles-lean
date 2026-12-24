module
public import Compact
public import Partition
public import Connect
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

universe u

/-- Outstanding construction. The finite states, single-edge identity estimates,
local limit, root degree bounds and zero-temperature recursion must all be supplied. -/
structure TreeModel where
  graph : ∀ i, Ensemble i
  law : ℕ → ℕ → ℝ → ProbabilityMeasure ℝ
  local_response : ∀ i j c, 0 ≤ c →
    Tendsto (fun n ↦ response (freeEnergy (graph i).s j n) c) atTop
      (𝓝 (heat (i+2) j (law i j c)))
  degree : ∀ i c, 1 < c → DegreeControl (i+2) c (fun j ↦ law i j c)
  upper : ∀ i j c, 1 < c → ∀ᵐ x ∂(law i j c : Measure ℝ), x ≤ ((i+2:ℕ):ℝ)+1
  equation : ∀ i c, 1 < c → LimitEquation (i+2) c (fun j ↦ law i j c)

def TreeModel.edge (w : TreeModel) : EdgeModel where
  Y := fun i ↦ freeEnergy (w.graph i).s
  H := fun i j c ↦ heat (i+2) j (w.law i j c)
  x := fun i j ↦ log (base i j)/temp j
  edit := fun i ↦ (w.graph i).edit
  anchor := fun i ↦ (w.graph i).anchor
  error := fun i ↦ (w.graph i).error
  local_limit := w.local_response
  zero_temp := fun i c hc ↦ clusters_of_laws (by omega) hc (w.degree i c hc)
    (fun j ↦ w.upper i j c hc) (w.equation i c hc)

/-- Conditional on the construction of the specified finite states and tree laws. -/
theorem theorem12_of_model (w : TreeModel) : Theorem12.{u} :=
  from_tree w.edge.interpolate

#print axioms theorem12_of_model
end LongCycles
