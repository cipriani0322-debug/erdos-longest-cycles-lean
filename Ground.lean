module
public import Decompose
public import Enumerate
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Matching
open scoped Classical
variable {n k K : ℕ} {G : Graph n} {H : Finset (Edge n)} {V : Finset (Fin n)}


def full (e : Edge n) (K : ℕ) : Move n := ({u e,v e},2*K)

theorem act_full {s : State n} {e : Edge n} (he : e ∉ H) (K : ℕ)
    (ok : 0 < s.slots (u e) ∧ 0 < s.slots (v e)) (x : Fin n) :
    (act s (full e K)).slots x + deg (insert e H) x = s.slots x + deg H x := by
  rw [deg_insert he]
  simp only [act,full,Finset.mem_insert,Finset.mem_singleton,endpoints,Sym2.mem_iff]
  split
  · rename_i h
    rcases h with rfl|rfl <;> omega
  · omega

theorem gain_insert {e : Edge n} (he : e ∉ H) (K : ℕ) (V : Finset (Fin n)) :
    gain K (insert e H) V = gain K H V + 2*K := by
  rw [gain,gain,Finset.card_insert_of_notMem he]
  push_cast
  ring

theorem realize (K : ℕ) (E : List (Edge n)) (nd : E.Nodup) (h : Fits H V)
    (sub : ∀ e ∈ H, e ∈ E) :
    ∃ s ∈ run K E, s.energy = gain K H V ∧ ∀ x, s.slots x + deg H x = cap V x := by
  induction E generalizing H with
  | nil =>
    have emp : H = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e he ↦ by
      simpa using sub e he)
    subst H
    refine ⟨initial K V,?_,by simp [initial,gain],by simp [initial,deg,incident]⟩
    simp [run,start]
  | cons e E ih =>
    obtain ⟨_,nd'⟩ := List.nodup_cons.mp nd
    by_cases he : e ∈ H
    · let A := H.erase e
      have no : e ∉ A := Finset.notMem_erase _ _
      have eq : H = insert e A := (Finset.insert_erase he).symm
      have ha : Fits A V := fun x ↦ (deg_mono (Finset.erase_subset ..) x).trans (h x)
      have sb : ∀ a ∈ A, a ∈ E := fun a h' ↦
        (List.mem_cons.mp (sub a (Finset.mem_erase.mp h').2)).resolve_left
          (Finset.mem_erase.mp h').1
      obtain ⟨s,hs,ee,cap'⟩ := ih nd' ha sb
      have pos (x : Fin n) (hx : x ∈ e.val) : 0 < s.slots x := by
        have t := h x
        rw [eq,deg_insert no,ite_eq_left hx] at t
        have := cap' x
        omega
      have pu : 0 < s.slots (u e) := pos _ (by rw [endpoints]; exact Sym2.mem_mk_left ..)
      have pv : 0 < s.slots (v e) := pos _ (by rw [endpoints]; exact Sym2.mem_mk_right ..)
      refine ⟨act s (full e K),List.mem_flatMap.mpr ⟨s,hs,?_⟩,?_,?_⟩
      · rw [expand_eq]
        exact List.mem_append.mpr (Or.inr (List.mem_replicate.mpr ⟨(Nat.mul_pos pu pv).ne',rfl⟩))
      · rw [eq,gain_insert no]
        exact congrArg (· + 2*(K:ℤ)) ee
      · intro x
        rw [eq,act_full no K ⟨pu,pv⟩,cap' x]
    · obtain ⟨s,hs,ee,cap'⟩ := ih nd' h (fun a ha ↦
        (List.mem_cons.mp (sub a ha)).resolve_left fun h' ↦ he (h' ▸ ha))
      refine ⟨s,List.mem_flatMap.mpr ⟨s,hs,?_⟩,ee,cap'⟩
      rw [expand_eq]
      simp


theorem recover (K : ℕ) (E : List (Edge n)) (nd : E.Nodup) (s : State n) (hs : s ∈ run K E) :
    ∃ (H : Finset (Edge n)) (V : Finset (Fin n)), (∀ e ∈ H, e ∈ E) ∧
      s.energy ≤ gain K H V ∧ ∀ x, s.slots x + deg H x ≤ cap V x := by
  induction E generalizing s with
  | nil =>
    obtain ⟨V,_,rfl⟩ := List.mem_map.mp hs
    exact ⟨∅,V,by simp,by simp [initial,gain],by simp [initial,deg,incident]⟩
  | cons e E ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hs
    obtain ⟨A,V,sub,low,rem⟩ := ih nd' r hr
    have no : e ∉ A := fun he ↦ ne (sub e he)
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp h
    obtain ⟨ht,rfl⟩ := List.mem_replicate.mp hb
    by_cases eq : a = full e K
    · subst a
      have ok : 0 < r.slots (u e) ∧ 0 < r.slots (v e) := by
        simp [mult,full,diff] at ht
        omega
      refine ⟨insert e A,V,?_,?_,?_⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl|hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub d hd)
      · rw [gain_insert no]
        exact add_le_add low le_rfl
      · intro x
        rw [act_full no K ok]
        exact rem x
    · have le : a.2 ≤ 0 := by
        simp only [moves,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> first | exact (eq rfl).elim | dsimp; omega
      refine ⟨A,V,fun d hd ↦ List.mem_cons_of_mem _ (sub d hd),?_,?_⟩
      · exact (add_le_of_nonpos_right le).trans low
      · intro x
        exact (Nat.add_le_add_right (Nat.sub_le _ _) _).trans (rem x)

theorem energy_bound (K : ℕ) (hk : 1 ≤ K) (G : Graph n) (s : State n) (h : s ∈ space K G) :
    s.energy ≤ F K G := by
  obtain ⟨H,V,sub,le,hv⟩ := recover K _ (Finset.nodup_toList (edges G)) _ h
  apply le.trans (upper (H := H) (V := V) hk ?_ ?_)
  · exact fun x ↦ (Nat.le_add_left ..).trans (hv x)
  · intro e he
    simpa using sub e he

theorem energy_attained (K : ℕ) (G : Graph n) :
    ∃ s ∈ space K G, s.energy = F K G := by
  obtain ⟨H,V,sub,fit,eq⟩ := lower G K
  obtain ⟨s,hs,he,_⟩ := realize K _ (Finset.nodup_toList (edges G)) fit
    (fun e he ↦ by simpa using sub he)
  exact ⟨s,hs,he.trans eq⟩

#print axioms energy_bound
#print axioms energy_attained
end Matching
end LongCycles
