module
public import Segments
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

variable {n m l t r : ℕ} {G J : Graph n}
namespace Lines

def ent (p : Lines G l m) (h : 2*t ≤ l) (i : Fin m) (x : Fin t) : Fin n :=
  p.v i ⟨x.val,by omega⟩
def exitV (p : Lines G l m) (h : 2*t ≤ l) (i : Fin m) (x : Fin t) : Fin n :=
  p.v i ⟨l-t+x.val,by omega⟩
def Arc (p : Lines G l m) (h : 2*t ≤ l) (J : Graph n) (i j : Fin m) : Prop :=
  ∃ x y : Fin t, adj J (p.exitV h i x) (p.ent h j y)

def inside (p : Lines G l m) (Q : List (Fin m)) (z : Fin n) : Prop :=
  ∃ i ∈ Q, ∃ x, p.v i x = z

theorem piece (p : Lines G l m) (h : 2*t ≤ l) (i : Fin m) (x y : Fin t) (J : Graph n) :
    ∃ W : List (Fin n), W.Nodup ∧ W.IsChain (adj (G ∪ J)) ∧
      W.head? = some (p.ent h i x) ∧ W.getLast? = some (p.exitV h i y) ∧
      l-2*t ≤ W.length ∧ ∀ z ∈ W, ∃ a, p.v i a = z := by
  let k := l-t+y.val+1-x.val
  let pos : Fin k → Fin l := fun a ↦ ⟨x.val+a.val,by unfold k at a; omega⟩
  let W := List.ofFn fun a ↦ p.v i (pos a)
  have hw : W.length = k := List.length_ofFn
  have kp : 0 < k := by unfold k; omega
  have ne : W ≠ [] := by intro e; simp [e] at hw; omega
  refine ⟨W,?_,?_,?_,?_,by unfold k at *; omega,?_⟩
  · apply List.nodup_iff_injective_get.mpr
    intro a b eq
    simp only [W,List.get_eq_getElem,List.getElem_ofFn,(p.v i).injective.eq_iff,
      pos,Fin.mk.injEq,Nat.add_left_cancel_iff] at eq
    exact Fin.ext eq
  · apply List.isChain_iff_getElem.mpr
    intro a ha
    have ht : x.val+a+1 < l := by unfold k at hw; omega
    obtain ⟨e,he,hv⟩ := p.path i (x.val+a) ht
    refine ⟨e,Or.inl he,?_⟩
    simp only [W,List.getElem_ofFn,pos,← Nat.add_assoc]
    exact hv
  · rw [List.head?_eq_some_head ne, List.head_eq_getElem]
    simp [W,pos,ent]
  · rw [List.getLast?_eq_some_getLast ne,List.getLast_eq_getElem]
    simp only [W,List.getElem_ofFn,pos,List.length_ofFn,exitV,Option.some.injEq,
      (p.v i).injective.eq_iff,Fin.mk.injEq]
    unfold k
    omega
  · intro z hz
    obtain ⟨a,ha,e⟩ := List.getElem_of_mem hz
    simp only [W,List.getElem_ofFn] at e
    exact ⟨_,e⟩


theorem stitch (p : Lines G l m) (h : 2*t ≤ l) (J : Graph n) (i : Fin m)
    (R : List (Fin m)) (nd : (i::R).Nodup) (ch : (i::R).IsChain (p.Arc h J))
    (x y : Fin t) :
    ∃ W : List (Fin n), W.Nodup ∧ W.IsChain (adj (G ∪ J)) ∧
      W.head? = some (p.ent h i x) ∧
      W.getLast? = some (p.exitV h ((i::R).getLast (by simp)) y) ∧
      (i::R).length*(l-2*t) ≤ W.length ∧ ∀ z ∈ W, p.inside (i::R) z := by
  induction R generalizing i x with
  | nil =>
    obtain ⟨W,nw,cw,fh,lg,ln,sub⟩ := p.piece h i x y J
    exact ⟨W,nw,cw,fh,lg,by simpa using ln, fun z hz ↦ ⟨i,by simp,sub z hz⟩⟩
  | cons j R ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨⟨u,v,he⟩,path⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨U,nu,cu,hu,lu,su,subu⟩ := p.piece h i x u J
    obtain ⟨V,nv,cv,hv,lv,sv,subv⟩ := ih j nd' path v
    have une : U ≠ [] := by intro e; simp [e] at hu
    have vne : V ≠ [] := by intro e; simp [e] at hv
    refine ⟨U++V, List.nodup_append.mpr ⟨nu,nv,?_⟩, List.isChain_append.mpr ⟨cu,cv,?_⟩,
      ?_,?_,?_,?_⟩
    · intro a ha b hb eq
      obtain ⟨z,hz⟩ := subu a ha
      obtain ⟨k,hk,w,hw⟩ := subv b hb
      have e := p.sep i k z w (by rw [hz,hw,eq])
      exact no (e.symm ▸ hk)
    · intro a ha b hb
      rw [lu] at ha
      rw [hv] at hb
      obtain rfl := Option.mem_some_iff.mp ha
      obtain rfl := Option.mem_some_iff.mp hb
      obtain ⟨e,hee,eq⟩ := he
      exact ⟨e,Or.inr hee,eq⟩
    · simp [List.head?_append,hu]
    · simp [List.getLast?_append,lv]
    · rw [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · intro z hz
      rcases List.mem_append.mp hz with a|b
      · exact ⟨i,by simp,subu z a⟩
      · obtain ⟨k,hk,hv'⟩ := subv z b
        exact ⟨k,List.mem_cons_of_mem _ hk,hv'⟩

theorem splice (p : Lines G l m) (h : 2*t+3 ≤ l) (J : Graph n)
    (hr : 1 ≤ r) (hn : 4*r < m)
    (hc : ErdosAudit.Crossing (p.Arc (by omega : 2*t ≤ l) J) r) :
    (m-4*r)*(l-2*t) ≤ L (G ∪ J) := by
  have h' : 2*t ≤ l := by omega
  have cross := ErdosAudit.directedCycle hc hr (by simpa using hn)
  rw [Fintype.card_fin] at cross
  obtain ⟨Q,nd,path,sz,hp,back⟩ := cross
  cases Q with
  | nil => simp at hp
  | cons i R =>
    have be : p.Arc h' J ((i::R).getLast (by simp)) i := by
      rw [List.getLast_eq_getElem]
      exact back
    obtain ⟨x,y,edge⟩ := be
    obtain ⟨W,nw,cw,fh,lg,ln,_⟩ := p.stitch h' J i R nd path y x
    have ht : 3 ≤ W.length := by
      have a := Nat.mul_le_mul_right (l-2*t) (show 1 ≤ (i::R).length by simp)
      rw [one_mul] at a
      omega
    have ne : W ≠ [] := by intro e; simp [e] at ht
    let v : Fin W.length ↪ Fin n := ⟨W.get,List.nodup_iff_injective_get.mp nw⟩
    have cyc : Cycle (G ∪ J) v := by
      refine ⟨fun a ha ↦ cw.getElem a ha,ht,?_⟩
      rw [List.head?_eq_some_head ne,List.head_eq_getElem,Option.some.injEq] at fh
      rw [List.getLast?_eq_some_getLast ne,List.getLast_eq_getElem,Option.some.injEq] at lg
      change adj _ W[W.length-1] W[0]
      rw [lg,fh]
      obtain ⟨e,he,eq⟩ := edge
      exact ⟨e,Or.inr he,eq⟩
    have wn : W.length ≤ n := by simpa using Fintype.card_le_of_injective _ v.injective
    have ub : W.length ≤ L (G ∪ J) :=
      best_ge (q := fun k ↦ ∃ w : Fin k ↪ Fin n, Cycle (G ∪ J) w) wn ⟨v,cyc⟩
    exact (Nat.mul_le_mul_right _ (by omega : m-4*r ≤ (i::R).length)).trans (ln.trans ub)

end Lines
end LongCycles
