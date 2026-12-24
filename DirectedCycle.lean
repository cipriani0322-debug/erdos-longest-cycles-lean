module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Push

/-! A self-contained directed depth-first search proof of Lemma 6.1. -/
@[expose] public section
namespace ErdosAudit
variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → V → Prop} {r : ℕ}

/-- Every ordered pair of disjoint r-sets has an edge in the requested direction. -/
def Crossing (E : V → V → Prop) (r : ℕ) : Prop :=
  ∀ A B : Finset V, A.card = r → B.card = r → Disjoint A B →
    ∃ x ∈ A, ∃ y ∈ B, E x y


/-- The stack is stored last vertex first. S is finished, T is unvisited. -/
private theorem dfs (cross : Crossing E r) (hn : 4*r < Fintype.card V)
    (S T : Finset V) (L : List V)
    (sz : S.card + T.card + L.length = Fintype.card V)
    (small : S.card ≤ r)
    (cut : ∀ x ∈ S, x ∉ T ∧ ∀ y ∈ T, ¬ E x y)
    (fresh : ∀ x ∈ L, x ∉ S ∧ x ∉ T)
    (nd : L.Nodup) (path : L.IsChain (fun x y ↦ E y x)) :
    ∃ P : List V, P.Nodup ∧ P.IsChain E ∧ Fintype.card V + 1 ≤ P.length + 2*r := by
  by_cases done : S.card = r
  · have ts : T.card < r := by
      by_contra! big
      obtain ⟨B, sub, card⟩ := Finset.exists_subset_card_eq big
      obtain ⟨x,hx,y,hy,e⟩ := cross S B done card
        (Finset.disjoint_left.mpr fun x hx hxb ↦ (cut x hx).1 (sub hxb))
      exact (cut x hx).2 y (sub hy) e
    exact ⟨L.reverse, List.nodup_reverse.mpr nd, List.isChain_reverse.mpr path,
      by rw [List.length_reverse]; omega⟩
  by_cases push : ∃ y ∈ T, ∀ x ∈ L.head?, E x y
  · obtain ⟨y, hy, edge⟩ := push
    have tp := Finset.card_pos.mpr (show T.Nonempty from ⟨y,hy⟩)
    have ec := Finset.card_erase_of_mem hy
    have ny : y ∉ L := fun h ↦ (fresh y h).2 hy
    refine dfs cross hn S (T.erase y) (y::L) (by simp only [List.length_cons]; omega)
      small ?_ ?_ (List.nodup_cons.mpr ⟨ny, nd⟩) (path.cons ?_)
    · intro x hx
      exact ⟨fun ht ↦ (cut x hx).1 (Finset.mem_of_mem_erase ht),
        fun z hz ↦ (cut x hx).2 z (Finset.mem_of_mem_erase hz)⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ⟨fun hs ↦ (cut x hs).1 hy, Finset.notMem_erase _ _⟩
      · exact ⟨(fresh x h).1, fun hz ↦ (fresh x h).2 (Finset.mem_of_mem_erase hz)⟩
    · exact edge
  cases hL : L with
  | nil =>
    rw [hL] at sz push
    simp only [List.length_nil] at sz
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    exact False.elim (push ⟨y, hy, by simp⟩)
  | cons x xs =>
    rw [hL] at sz fresh nd path push
    have fx := fresh x (by simp)
    have sc := Finset.card_insert_of_notMem fx.1
    have n := List.nodup_cons.mp nd
    simp only [List.length_cons] at sz
    refine dfs cross hn (insert x S) T xs (by omega) (by omega) ?_ ?_ n.2 path.tail
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact ⟨fx.2, fun y hy e ↦ push ⟨y,hy, by simpa using e⟩⟩
      · exact cut z h
    · intro z hz
      have f := fresh z (List.mem_cons_of_mem _ hz)
      refine ⟨?_, f.2⟩
      intro hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact n.1 hz
      · exact f.1 h
termination_by 2*T.card + L.length
decreasing_by
  all_goals
    simp_wf
    try rw [hL, List.length_cons]
    omega


/-- A simple directed cycle, with no duplicate copy of the starting vertex. -/
def LongCycle (E : V → V → Prop) (m : ℕ) : Prop :=
  ∃ Q : List V, Q.Nodup ∧ Q.IsChain E ∧ m ≤ Q.length ∧
    ∃ h : 0 < Q.length, E (Q[Q.length - 1]'(by omega)) Q[0]

/-- Lemma 6.1, with the stronger bound proved in the final line of its proof. -/
theorem directedCycle (cross : Crossing E r) (hr : 1 ≤ r) (hn : 4*r < Fintype.card V) :
    LongCycle E (Fintype.card V - 4*r + 3) := by
  obtain ⟨P,nd,chain,len⟩ := dfs cross hn ∅ Finset.univ [] (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have a := nd.sublist (List.drop_sublist (P.length-r) P)
  have b := nd.sublist (List.take_sublist r P)
  have ha : (P.drop (P.length-r)).toFinset.card = r := by
    rw [List.toFinset_card_of_nodup a, List.length_drop]; omega
  have hb : (P.take r).toFinset.card = r := by
    rw [List.toFinset_card_of_nodup b, List.length_take]; omega
  have dis : Disjoint (P.drop (P.length-r)).toFinset (P.take r).toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,ei⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    obtain ⟨j,hj,ej⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
    rw [List.getElem_drop] at ei
    rw [List.getElem_take] at ej
    have eq := nd.getElem_inj_iff.mp (ei.trans ej.symm)
    rw [List.length_take] at hj
    omega
  obtain ⟨x,hx,y,hy,e⟩ := cross _ _ ha hb dis
  obtain ⟨i,hi,ei⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  obtain ⟨j,hj,ej⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
  rw [List.getElem_drop] at ei
  rw [List.getElem_take] at ej
  have hi' := hi
  have hj' := hj
  rw [List.length_drop] at hi'
  rw [List.length_take] at hj'
  let k := P.length-r+i
  have hkj : j ≤ k := by unfold k; omega
  have hkp : k < P.length := by unfold k; omega
  let Q := (P.take (k+1)).drop j
  have lenQ : Q.length = k+1-j := by
    unfold Q
    rw [List.length_drop, List.length_take]; omega
  have sz : Fintype.card V - 4*r + 3 ≤ Q.length := by unfold k at *; omega
  have pos : 0 < Q.length := by omega
  refine ⟨Q, (nd.sublist (List.take_sublist _ P)).sublist (List.drop_sublist _ _),
    (chain.take _).drop _, sz, pos, ?_⟩
  have last : (Q[Q.length - 1]'(by omega)) = x := by
    unfold Q
    rw [List.getElem_drop, List.getElem_take]
    convert ei using 2
    simp only [List.length_drop, List.length_take]
    unfold k at *
    omega
  have first : Q[0] = y := by
    unfold Q
    rw [List.getElem_drop, List.getElem_take]
    exact ej
  rwa [last, first]

#print axioms directedCycle
end ErdosAudit
