module
public import Degree
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Matching
open scoped Classical
variable {n k K : ℕ} {G : Graph n} {H : Finset (Edge n)} {V : Finset (Fin n)}


theorem fits_links (f : Fin k ↪ Fin n) : Fits (links f) (verts f) := by
  intro x
  by_cases h : x ∈ verts f
  · rw [cap,ite_eq_left h]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (deg_links f i).trans (by split <;> omega)
  · have e : incident (links f) x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨he,hx⟩ := Finset.mem_filter.mp ha
      exact h (touches he hx)
    simp [deg,e]

theorem fits_loop (f : Fin k ↪ Fin n) (hk : 3 ≤ k) {e : Edge n}
    (he : e.val = s(f ⟨k-1, by omega⟩,f ⟨0, by omega⟩)) :
    e ∉ links f ∧ Fits (insert e (links f)) (verts f) := by
  have no : e ∉ links f := by
    intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    simp only [link,Sym2.eq_iff,f.injective.eq_iff,Fin.mk.injEq] at he
    omega
  refine ⟨no,?_⟩
  intro x
  rw [deg_insert no]
  split
  · rename_i hx
    have ex : ∃ i, x = f i ∧ (i.val = 0 ∨ i.val+1 = k) := by
      rw [he,Sym2.mem_iff] at hx
      rcases hx with h|h <;> exact ⟨_,h,by dsimp; omega⟩
    obtain ⟨i,rfl,hi⟩ := ex
    have a := deg_links f i
    rw [ite_eq_left hi] at a
    rw [cap,ite_eq_left (show f i ∈ verts f from Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)]
    omega
  · exact fits_links f x

theorem block_lower (K : ℕ) {b : Block n} (h : b.isValid G) :
    ∃ H : Finset (Edge n), (↑H : Graph n) ⊆ G ∧ Fits H b.support ∧
      gain K H b.support = (b.len:ℤ) - if b.closed = false then 2*(K:ℤ) else 0 := by
  have sub : (↑(links b.vertices) : Graph n) ⊆ G := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact link_valid (valid_path h) i
  have sz : (links b.vertices).card = b.len-1 := by
    rw [links,Finset.card_image_of_injective _ (link_inj _), Finset.card_univ,Fintype.card_fin]
  have hl := h.1
  by_cases hc : b.closed = true
  · have cy : Cycle G b.vertices := by simpa [hc] using h.2
    obtain ⟨hk,e,he,eq⟩ := cy.2
    obtain ⟨ne,fit⟩ := fits_loop b.vertices hk eq
    refine ⟨insert e (links b.vertices),?_,fit,?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset he sub
    · rw [gain,Finset.card_insert_of_notMem ne,sz,Nat.sub_add_cancel (by omega),Block.card]
      simp only [hc, Bool.true_eq_false, ↓reduceIte]
      ring
  · refine ⟨links b.vertices,sub,fits_links _,?_⟩
    rw [gain,sz,Block.card,Nat.cast_sub (by omega : 1 ≤ b.len),
      ite_eq_left (Bool.eq_false_iff.mpr hc)]
    push_cast
    ring

theorem disj_fits {H' : Finset (Edge n)} {V' : Finset (Fin n)}
    (a : Fits H V) (b : Fits H' V') (s : Disjoint V V') :
    Disjoint H H' ∧ Fits (H ∪ H') (V ∪ V') := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro e he he'
    have h : u e ∈ e.val := by rw [endpoints]; exact Sym2.mem_mk_left ..
    exact Finset.disjoint_left.mp s (cover a he h) (cover b he' h)
  intro x
  have e : incident (H ∪ H') x = incident H x ∪ incident H' x := Finset.filter_union ..
  rw [deg,e]
  apply le_trans (Finset.card_union_le _ _)
  apply le_trans (Nat.add_le_add (a x) (b x))
  have h : x ∈ V → x ∉ V' := fun t ↦ Finset.disjoint_left.mp s t
  simp only [cap,Finset.mem_union]
  by_cases hv : x ∈ V
  · simp [hv,h hv]
  · simp [hv]


theorem raw_insert {S : Finset (Block n)} {b : Block n} (K : ℕ) (h : b ∉ S) :
    raw K (insert b S) = (b.len - (if b.closed = false then 2*(K:ℤ) else 0)) + raw K S := by
  have nf : b ∉ S.filter (fun a ↦ a.closed = false) := fun a ↦ h (Finset.mem_filter.mp a).1
  rw [raw,raw, Finset.sum_insert h,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem nf]
    push_cast
    ring
  · push_cast
    ring

theorem gain_union {H' : Finset (Edge n)} {V' : Finset (Fin n)}
    (K : ℕ) (a : Disjoint H H') (b : Disjoint V V') :
    gain K (H ∪ H') (V ∪ V') = gain K H V + gain K H' V' := by
  rw [gain,gain,gain,Finset.card_union_of_disjoint a,Finset.card_union_of_disjoint b]
  push_cast
  ring

theorem pack_lower (K : ℕ) {S : Finset (Block n)} (h : Packing G S) :
    ∃ H : Finset (Edge n), (↑H : Graph n) ⊆ G ∧ Fits H (S.biUnion Block.support) ∧
      gain K H (S.biUnion Block.support) = raw K S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [Fits,deg,incident],by simp [gain,raw]⟩
  | @insert b S hb ih =>
    have hs : S ⊆ insert b S := Finset.subset_insert ..
    have ps : Packing G S :=
      ⟨fun a ha ↦ h.1 a (hs ha),fun _ ha _ hd ↦ h.2 (hs ha) (hs hd)⟩
    have d : Disjoint b.support (S.biUnion Block.support) := by
      apply Finset.disjoint_left.mpr
      intro x hx ht
      obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp ht
      exact Finset.disjoint_left.mp (h.2 (Finset.mem_insert_self ..) (hs ha)
        (fun e ↦ hb (e.symm ▸ ha))) hx he
    obtain ⟨A,hA,fa,ga⟩ := block_lower K (h.1 b (Finset.mem_insert_self ..))
    obtain ⟨B,hB,fb,gb⟩ := ih ps
    obtain ⟨ds,f⟩ := disj_fits fa fb d
    rw [Finset.biUnion_insert,raw_insert K hb]
    refine ⟨A ∪ B,?_,f,?_⟩
    · rw [Finset.coe_union]; exact Set.union_subset hA hB
    · rw [gain_union _ ds d,ga,gb]

theorem lower (G : Graph n) (K : ℕ) :
    ∃ (H : Finset (Edge n)) (V : Finset (Fin n)), (↑H : Graph n) ⊆ G ∧
      Fits H V ∧ gain K H V = F K G := by
  obtain ⟨S,hS,hs⟩ := F_attained K G
  by_cases hp : F K G = 0
  · exact ⟨∅,∅,by simp,by simp [Fits,deg,incident],by simp [gain,hp]⟩
  obtain ⟨A,hA,hf,hg⟩ := pack_lower K hS
  refine ⟨A,_,hA,hf,?_⟩
  rw [hg]
  unfold score at hs
  unfold raw
  omega
end Matching
end LongCycles
