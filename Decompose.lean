module
public import Component
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Matching
open scoped Classical
variable {n k K : ℕ} {G : Graph n} {H : Finset (Edge n)} {V : Finset (Fin n)}


theorem verts_subset {f : Fin k ↪ Fin n} (hp : Path (↑H : Graph n) f) (hk : 2 ≤ k)
    (hs : Fits H V) : verts f ⊆ V := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  by_cases h : i.val+1 < k
  · apply cover hs (e := link f ⟨i.val,by omega⟩) (link_valid hp _)
    exact Sym2.mem_mk_left .. 
  · apply cover hs (e := link f ⟨i.val-1,by omega⟩) (link_valid hp _)
    apply Sym2.mem_iff.mpr
    exact Or.inr (congrArg f (Fin.ext (by dsimp; omega)))

theorem remove (f : Fin k ↪ Fin n) (hs : Fits H V) :
    Fits (H \ touched f H) (V \ verts f) := by
  intro x
  by_cases h : x ∈ verts f
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have no : incident (H \ touched f H) (f i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨a,hx⟩ := Finset.mem_filter.mp he
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp a
      exact h2 (Finset.mem_filter.mpr ⟨h1,i,hx⟩)
    simp [deg,no]
  · apply le_trans (deg_mono (Finset.sdiff_subset) _)
    simpa [cap,h] using hs x

theorem gain_split {A : Finset (Edge n)} {S : Finset (Fin n)}
    (ha : A ⊆ H) (hb : S ⊆ V) :
    gain K H V = gain K A S + gain K (H \ A) (V \ S) := by
  rw [gain,gain,gain,Finset.card_sdiff_of_subset ha,Finset.card_sdiff_of_subset hb,
    Nat.cast_sub (Finset.card_le_card ha), Nat.cast_sub (Finset.card_le_card hb)]
  ring

theorem valid_in {b : Block n} (h : b.isValid (↑H : Graph n)) (sub : (↑H : Graph n) ⊆ G) :
    b.isValid G := by
  have t {x y : Fin n} : adj (↑H : Graph n) x y → adj G x y := by
    rintro ⟨e,he,eq⟩
    exact ⟨e,sub he,eq⟩
  have p : Path G b.vertices := fun i hi ↦ t (valid_path h i hi)
  refine ⟨h.1,?_⟩
  split
  · rename_i c
    have cy : Cycle (↑H : Graph n) b.vertices := by simpa [c] using h.2
    obtain ⟨k,ed⟩ := cy.2
    exact ⟨p,k,t ed⟩
  · exact p

theorem decompose (hk : 1 ≤ K) (hs : Fits H V) (sub : (↑H : Graph n) ⊆ G) :
    ∃ S, Packing G S ∧ (∀ b ∈ S, b.support ⊆ V) ∧ gain K H V ≤ raw K S := by
  induction V using Finset.strongInductionOn generalizing H with
  | _ V ih =>
    by_cases h : H = ∅
    · refine ⟨∅,by simp [Packing],by simp,?_⟩
      simp [gain,h,raw]
      exact mul_nonneg (by omega) (by positivity)
    obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr h
    let k := P (↑H : Graph n)
    have kp : 2 ≤ k := two he
    obtain ⟨f,hp⟩ := path_prefix (↑H : Graph n) (by omega : 0 < k) le_rfl
    have sv := verts_subset hp kp hs
    have st : touched f H ⊆ H := Finset.filter_subset .. 
    have vs : V \ verts f ⊂ V := by
      refine ⟨Finset.sdiff_subset,?_⟩
      intro bad
      have hx : f ⟨0,by omega⟩ ∈ verts f := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
      exact (Finset.mem_sdiff.mp (bad (sv hx))).2 hx
    obtain ⟨b,vb,sb,gb⟩ := component K hp rfl kp hs
    obtain ⟨S,ps,pv,gs⟩ := ih _ vs (remove f hs) (fun _ ha ↦ sub (Finset.mem_sdiff.mp ha).1)
    have dis (a : Block n) (ha : a ∈ S) : Disjoint b.support a.support := by
      rw [sb]
      exact Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp (pv a ha hy)).2 hx
    have no : b ∉ S := by
      intro h
      have hx : f ⟨0,by omega⟩ ∈ b.support := by
        rw [sb]; exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
      exact Finset.disjoint_left.mp (dis b h) hx hx
    refine ⟨insert b S,⟨?_,?_⟩,?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact valid_in vb sub
      · exact ps.1 a ha
    · intro a ha z hz ne
      rcases Finset.mem_insert.mp ha with rfl|ha₁ <;> rcases Finset.mem_insert.mp hz with rfl|hz₁
      · exact (ne rfl).elim
      · exact dis _ hz₁
      · exact (dis _ ha₁).symm
      · exact ps.2 ha₁ hz₁ ne
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · rwa [sb]
      · exact (pv a ha).trans Finset.sdiff_subset
    · rw [gain_split st sv,gb,raw_insert K no]
      exact add_le_add le_rfl gs

theorem upper (hk : 1 ≤ K) (hs : Fits H V) (sub : (↑H : Graph n) ⊆ G) :
    gain K H V ≤ F K G := by
  obtain ⟨_,ps,_,gs⟩ := decompose hk hs sub
  exact gs.trans (raw_le ps)

#print axioms upper
#print axioms lower
end Matching
end LongCycles
