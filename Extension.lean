module
public import PartitionSum
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Matching
open scoped Classical
variable {n k K : ℕ} {G : Graph n} {H : Finset (Edge n)} {V : Finset (Fin n)}


theorem total_append {α : Type} (S T : List α) (f : α → ℝ) :
    total (S++T) f = total S f + total T f := by simp [total]

theorem sum_branch (K j : ℕ) (e : Edge n) (s : State n) :
    total (expand K e s) (boltz j) =
      (1 + exp (temp j * (-2*((K:ℝ)+3)))) * boltz j s +
      exp (temp j * (-3)) * (free (u e) s * boltz j s + free (v e) s * boltz j s) +
      exp (temp j * (2*(K:ℝ))) * (free (u e) s * free (v e) s * boltz j s) := by
  rw [expand_eq]
  simp only [total_append,total_copies]
  rw [show total [s,act s (∅,-2*((K:ℤ)+3))] (boltz j) =
    boltz j s + boltz j (act s (∅,-2*((K:ℤ)+3))) by simp [total]]
  simp only [boltz_act,free]
  push_cast
  ring

theorem extension_sum (i j : ℕ) (e : Edge n) (G : Graph n) (h : e ∉ G) :
    (states i (insert e G)).Z j =
      factor (i+2) j (moments i j e G) * (states i G).Z j := by
  have p := (states i G).Z_pos j
  rw [sum_states i j (insert e G),total_insert _ h]
  simp only [sum_branch,total_add,total_mul]
  rw [← sum_states i j G]
  simp only [moments,moment,weighted,factor]
  field_simp

/-- Finite matching partition function with two labelled slots per old vertex,
aggregating the ten possibilities for each new edge by their multiplicities. -/
def gadget (i : ℕ) : Gadget i where
  s := states i
  empty := empty_sum i
  U := fun j ↦ moments i j
  bounded := fun j _ e G _ ↦ box_moments i j e G
  extension := fun j _ e G h ↦ extension_sum i j e G h

theorem gadgets_exist : Nonempty (∀ i, Gadget i) := ⟨gadget⟩

#print axioms gadget
#print axioms gadgets_exist
end Matching
end LongCycles
