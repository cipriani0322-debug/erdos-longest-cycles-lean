module
public import Forest
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


theorem separate {x : Fin n} {Y Y' : Finset (Fin n)} {G G' : Graph n}
    (nx : x ∉ Y) (nx' : x ∉ Y')
    (hg : ∀ e ∈ G, x ∉ e.val) (hg' : ∀ e ∈ G', x ∉ e.val)
    (h : star x Y.toList ∪ G = star x Y'.toList ∪ G') : Y = Y' ∧ G = G' := by
  constructor
  · ext y
    by_cases eq : x = y
    · subst y; simp [nx,nx']
    have a : link x y eq ∉ G := fun he ↦ hg _ he (by simp [link])
    have b : link x y eq ∉ G' := fun he ↦ hg' _ he (by simp [link])
    have := Set.ext_iff.mp h (link x y eq)
    simpa [a,b,mem_star] using this
  · ext e
    by_cases a : x ∈ e.val
    · exact iff_of_false (fun he ↦ hg e he a) (fun he ↦ hg' e he a)
    have b : e ∉ star x Y.toList := fun he ↦ a (star_in he)
    have b' : e ∉ star x Y'.toList := fun he ↦ a (star_in he)
    simpa [b,b'] using Set.ext_iff.mp h e

def heights (ts : List Tree) (l : List ℕ) := List.Forall₂ depth ts l
theorem repeat_depth (b : Fin d → Tree) {r : ℕ} (h : ∀ i, depth (b i) r) :
    heights (List.ofFn b) (List.replicate d r) := by
  induction d with
  | zero => simp [heights]
  | succ d ih =>
    rw [List.ofFn_succ,List.replicate_succ]
    exact .cons (h 0) (ih _ (fun i ↦ h i.succ))

theorem append_depth {ts us : List Tree} {l l' : List ℕ}
    (ht : heights ts l) (hu : heights us l') : heights (ts++us) (l++l') := by
  induction ht with
  | nil => exact hu
  | cons a _ ih => exact .cons a ih

theorem Forest.unique {G : Graph n} {ts ts' : List Tree} {V P : VList n} {l : List ℕ}
    (h : Forest G ts V P) (h' : Forest G ts' V P)
    (ht : heights ts l) (ht' : heights ts' l) : ts = ts' := by
  induction h generalizing ts' l with
  | nil => cases h'; rfl
  | tip _ ih =>
    cases ht with
    | cons a b =>
      cases h' with
      | tip g =>
        cases ht' with
        | cons _ c => rw [ih g b c]
      | grow =>
        cases ht' with
        | cons z _ => simp [depth] at a z; omega
  | @grow d b x G ts V P Y len hg nd _ ih =>
    cases ht with
    | @cons _ _ l0 l1 a ht =>
      generalize eq : star x Y.toList ∪ G = H at h'
      cases h' with
      | tip =>
        cases ht' with
        | cons z _ => simp [depth] at a z; omega
      | @grow d' b' _ G' ts'' _ _ Y' len' hg' nd' hh =>
        cases ht' with
        | cons a' ht' =>
          have nx : x ∉ Y := fun h ↦ (List.nodup_cons.mp nd).1
            (List.mem_append_left _ (Finset.mem_toList.mpr h))
          have nx' : x ∉ Y' := fun h ↦ (List.nodup_cons.mp nd').1
            (List.mem_append_left _ (Finset.mem_toList.mpr h))
          obtain ⟨rfl,rfl⟩ := separate nx nx' hg hg' eq
          have de := len'.symm.trans len
          subst de
          rw [depth] at a a'
          have ee := ih hh (append_depth (repeat_depth b a.2) ht)
            (append_depth (repeat_depth b' a'.2) ht')
          have eb : b = b' := by
            apply List.ofFn_injective
            have ee' := congrArg (List.take d') ee
            rwa [List.take_left' (by simp),List.take_left' (by simp)] at ee'
          subst b'
          rw [List.append_cancel_left ee]
end Local
end LongCycles
