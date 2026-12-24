module
public import Ground
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Matching
open scoped Classical
variable {n k K : ℕ} {G : Graph n} {H : Finset (Edge n)} {V : Finset (Fin n)}


def boltz (j : ℕ) (s : State n) := exp (temp j * (s.energy:ℝ))

def states (i : ℕ) (G : Graph n) : States i G where
  count := (space (i+2) G).length
  w := fun a ↦ (((space (i+2) G).get a).energy:ℝ)
  cap := space_size _ _
  upper := by
    intro a
    exact_mod_cast energy_bound (i+2) (by omega) G _ (List.get_mem _ a)
  attained := by
    obtain ⟨s,h,e⟩ := energy_attained (i+2) G
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨j,by exact_mod_cast e⟩

theorem sum_states (i j : ℕ) (G : Graph n) :
    (states i G).Z j = total (space (i+2) G) (boltz j) := by
  let L := space (i+2) G
  have e : total L (boltz j) = ∑ a : Fin L.length, boltz j (L.get a) := by
    rw [total,← List.sum_ofFn]
    exact congrArg List.sum ((congrArg (List.map (boltz j)) (List.ofFn_get L)).symm.trans
      List.map_ofFn)
  exact e.symm

theorem empty_sum (i j n : ℕ) :
    (states i (∅ : Graph n)).Z j = (base i j)^n := by
  let c := -(temp j)*(2*((i:ℝ)+2)-1)
  let S := (Finset.univ : Finset (Fin n))
  have e (V : Finset (Fin n)) : boltz j (initial (i+2) V) = ∏ _x ∈ V, exp c := by
    rw [Finset.prod_const,← exp_nat_mul]
    unfold boltz initial c
    simp only
    congr 1
    push_cast
    ring
  rw [sum_states,space,show edges (∅ : Graph n) = ∅ by ext; simp,Finset.toList_empty,
    run,start,total,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  have p := Finset.prod_one_add (f := fun _ : Fin n ↦ exp c) S
  simp only [Function.comp_apply,e]
  rw [← p,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem boltz_act (j : ℕ) (s : State n) (a : Move n) :
    boltz j (act s a) = exp (temp j * (a.2:ℝ)) * boltz j s := by
  simp only [boltz,act,Int.cast_add,mul_add,exp_add]
  rw [mul_comm]

def free (x : Fin n) (s : State n) : ℝ := s.slots x

def weighted (i j : ℕ) (G : Graph n) (f : State n → ℝ) :=
  total (space (i+2) G) (fun s ↦ f s * boltz j s)

def moment (i j : ℕ) (G : Graph n) (f : State n → ℝ) :=
  weighted i j G f / (states i G).Z j

theorem moment_bounds (i j : ℕ) (G : Graph n) (f : State n → ℝ)
    (M : ℝ) (h : ∀ s, Bnd s → f s ∈ Set.Icc 0 M) :
    moment i j G f ∈ Set.Icc 0 M := by
  have b (s : State n) (hs : s ∈ space (i+2) G) := h s (bnd _ _ _ hs)
  have p := (states i G).Z_pos j
  constructor
  · apply div_nonneg _ p.le
    apply List.sum_nonneg
    intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (b s hs).1 (exp_pos _).le
  · rw [moment,div_le_iff₀ p,sum_states,← total_mul]
    apply List.sum_le_sum
    intro s hs
    exact mul_le_mul_of_nonneg_right (b s hs).2 (exp_pos _).le

def moments (i j : ℕ) (e : Edge n) (G : Graph n) : Moments :=
  (moment i j G (free (u e)),moment i j G (free (v e)),
   moment i j G (fun s ↦ free (u e) s * free (v e) s))

theorem box_moments (i j : ℕ) (e : Edge n) (G : Graph n) : box (moments i j e G) := by
  have a (x : Fin n) (s : State n) (b : Bnd s) : free x s ∈ Set.Icc (0:ℝ) 2 :=
    ⟨Nat.cast_nonneg _,by unfold free; exact_mod_cast b x⟩
  refine ⟨moment_bounds i j G _ _ (a _),moment_bounds i j G _ _ (a _),
    moment_bounds i j G _ _ ?_⟩
  intro s hs
  have u' := a (u e) s hs
  have v' := a (v e) s hs
  exact ⟨mul_nonneg u'.1 v'.1,(mul_le_mul u'.2 v'.2 v'.1 (by norm_num)).trans (by norm_num)⟩

end Matching
end LongCycles
