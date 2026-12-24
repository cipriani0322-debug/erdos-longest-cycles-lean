module
public import LocalLimit
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


def peak {α : Type} [Fintype α] (a : ℝ) (f : α → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Option α ↦ i.elim a f)

section
variable {α : Type} [Fintype α] {a : ℝ} {f : α → ℝ}

theorem floor_le (a : ℝ) (f : α → ℝ) : a ≤ peak a f :=
  Finset.le_sup' (fun i : Option α ↦ i.elim a f) (Finset.mem_univ none)

theorem val_le (a : ℝ) (f : α → ℝ) (i : α) : f i ≤ peak a f :=
  Finset.le_sup' (fun i : Option α ↦ i.elim a f) (Finset.mem_univ (some i))

theorem peak_cases (a : ℝ) (f : α → ℝ) :
    peak a f = a ∨ ∃ i, peak a f = f i := by
  unfold peak
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Option α ↦ i.elim a f)
  cases i with
  | none => exact Or.inl eq
  | some i => exact Or.inr ⟨i,eq⟩

theorem peak_le {t : ℝ} (ha : a ≤ t) (h : ∀ i, f i ≤ t) : peak a f ≤ t := by
  rcases peak_cases a f with e | ⟨i,e⟩
  · exact e.le.trans ha
  · exact e.le.trans (h i)

theorem peak_cont {X : Type} [TopologicalSpace X] (a : ℝ) (f : X → α → ℝ)
    (h : ∀ i, Continuous (fun x ↦ f x i)) : Continuous fun x ↦ peak a (f x) := by
  let g : Option α → X → ℝ := fun o x ↦ o.elim a (f x)
  have cg : ∀ i ∈ Finset.univ, Continuous (g i) := by
    rintro (_|i) _
    · exact continuous_const
    · exact h i
  have eq : (fun x ↦ peak a (f x)) = Finset.univ.sup' Finset.univ_nonempty g := by
    ext x
    rw [Finset.sup'_apply]
    rfl
  rw [eq]
  exact Continuous.finset_sup' _ cg
end

def M (K : ℕ) := (K:ℝ)+3
def level (K : ℕ) (x : ℝ) := max 0 (K + min (M K) x)
def top (K : ℕ) (x : Fin d → ℝ) := peak 0 (fun i ↦ level K (x i))
def pair (K : ℕ) (x : Fin d → ℝ) (p : Fin d × Fin d) :=
  if p.1 = p.2 then level K (x p.1) else level K (x p.1) + level K (x p.2)
def bottom (K : ℕ) (x : Fin d → ℝ) := peak (2*(K:ℝ)-1) (pair K x)
def frozen (K : ℕ) (x : Fin d → ℝ) := K + top K x - bottom K x

theorem frozen_cont (K d : ℕ) : Continuous (frozen K (d := d)) := by
  unfold frozen top bottom
  refine (continuous_const.add (peak_cont _ _ ?_)).sub (peak_cont _ _ ?_)
  · intro i; unfold level; fun_prop
  · intro p
    by_cases h : p.1 = p.2 <;> simp only [pair,h,↓reduceIte] <;> unfold level <;> fun_prop

theorem base_le (K : ℕ) (x : Fin d → ℝ) : 2*(K:ℝ)-1 ≤ bottom K x := floor_le .. 

theorem level_le (K : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    level K (x i) ≤ top K x := val_le _ (fun i ↦ level K (x i)) i

theorem single_le (K : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    level K (x i) ≤ bottom K x := by
  simpa [pair,bottom] using val_le (2*(K:ℝ)-1) (pair K x) (i,i)

theorem pair_le (K : ℕ) (x : Fin d → ℝ) {i l : Fin d} (ne : i ≠ l) :
    level K (x i) + level K (x l) ≤ bottom K x := by
  simpa [pair,bottom,ne] using val_le (2*(K:ℝ)-1) (pair K x) (i,l)

theorem frozen_le (hk : 2 ≤ K) (x : Fin d → ℝ) : frozen K x ≤ K := by
  have k : (2:ℝ) ≤ K := by exact_mod_cast hk
  have t : top K x ≤ bottom K x := peak_le (by linarith [base_le K x]) (single_le K x)
  unfold frozen; linarith

theorem frozen_ge (hk : 2 ≤ K) (x : Fin d → ℝ) (hx : ∀ i, x i ≤ K) :
    -(K:ℝ) ≤ frozen K x := by
  have k : (2:ℝ) ≤ K := by exact_mod_cast hk
  have t : 0 ≤ top K x := floor_le ..
  have ub (i : Fin d) : level K (x i) ≤ 2*(K:ℝ) :=
    max_le (by linarith) (by linarith [min_le_right (M K) (x i),hx i])
  have b : bottom K x ≤ 2*(K:ℝ)+top K x := by
    apply peak_le (by linarith)
    rintro ⟨i,l⟩
    unfold pair
    split <;> linarith [ub i,level_le K x l]
  unfold frozen; linarith

