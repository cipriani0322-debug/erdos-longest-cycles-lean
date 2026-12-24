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


theorem two {e : Edge n} (he : e ∈ G) : 2 ≤ P G := by
  let f : Fin 2 ↪ Fin n := ⟨fun i ↦ if i.val = 0 then u e else v e,by
    intro i j h
    dsimp only at h
    split_ifs at h <;> first | omega | exact (diff e h).elim | exact (diff e h.symm).elim⟩
  have hp : Path G f := by
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨e,he,endpoints e⟩
  have sz := Fintype.card_le_of_injective _ f.injective
  exact best_ge (q := fun t ↦ ∃ g : Fin t ↪ Fin n, Path G g)
    (by simpa using sz) ⟨f,hp⟩

theorem maximal_right {f : Fin k ↪ Fin n} (hp : Path G f) (hm : k = P G)
    (hk : 2 ≤ k) {x : Fin n} (he : adj G (f ⟨k-1,by omega⟩) x) : x ∈ verts f := by
  by_contra no
  have neq (i : Fin k) : f i ≠ x := fun eq ↦ no
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
  let g : Fin (k+1) ↪ Fin n := ⟨fun i ↦ if h : i.val < k then f ⟨i.val,h⟩ else x,by
    intro i j e
    dsimp only at e
    split_ifs at e
    · exact Fin.ext (congrArg (@Fin.val k) (f.injective e))
    · exact (neq _ e).elim
    · exact (neq _ e.symm).elim
    · omega⟩
  have hg : Path G g := by
    intro i hi
    have ik : i < k := by omega
    change adj G (if h : i < k then f ⟨i,h⟩ else x)
      (if h : i+1 < k then f ⟨i+1,h⟩ else x)
    by_cases lt : i+1 < k
    · simpa [lt,ik] using hp i lt
    · have eq : i = k-1 := by omega
      simp only [ik,lt,↓reduceDIte]
      simpa only [eq] using he
  have sz := Fintype.card_le_of_injective _ g.injective
  have ub : k+1 ≤ P G := best_ge (q := fun t ↦ ∃ g : Fin t ↪ Fin n, Path G g)
    (by simpa using sz) ⟨g,hg⟩
  omega

theorem maximal_left {f : Fin k ↪ Fin n} (hp : Path G f) (hm : k = P G)
    (hk : 2 ≤ k) {x : Fin n} (he : adj G (f ⟨0,by omega⟩) x) : x ∈ verts f := by
  let g : Fin k ↪ Fin n := ⟨fun i ↦ f ⟨k-1-i.val,by omega⟩,by
    intro i j h
    have e := congrArg Fin.val (f.injective h)
    change k-1-i.val = k-1-j.val at e
    omega⟩
  have hg : Path G g := by
    intro i hi
    have a := adjacency_swap (hp (k-1-(i+1)) (by omega))
    have e : k-1-(i+1)+1 = k-1-i := by omega
    change adj G (f ⟨k-1-i,by omega⟩) (f ⟨k-1-(i+1),by omega⟩)
    simpa only [e] using a
  have e : adj G (g ⟨k-1,by omega⟩) x := by
    change adj G (f ⟨k-1-(k-1),by omega⟩) x
    simpa using he
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (maximal_right hg hm hk e)
  exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hi⟩

theorem outer {f : Fin k ↪ Fin n} (hp : Path (↑H : Graph n) f) (hs : Fits H V)
    {e : Edge n} (he : e ∈ H) (no : e ∉ links f)
    (i : Fin k) (h : f i ∈ e.val) : i.val = 0 ∨ i.val+1 = k := by
  by_contra! hi
  let a : Fin (k-1) := ⟨i.val-1,by omega⟩
  let b : Fin (k-1) := ⟨i.val,by omega⟩
  have ha : f i ∈ (link f a).val := Sym2.mem_iff.mpr
    (Or.inr (congrArg f (Fin.ext (by unfold a; dsimp; omega))))
  have hb : f i ∈ (link f b).val := Sym2.mem_iff.mpr (Or.inl rfl)
  have ne (z : Fin (k-1)) : e ≠ link f z := fun eq ↦ no
    (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,eq.symm⟩)
  have l : 2 < (incident H (f i)).card := Finset.two_lt_card.mpr
    ⟨e,Finset.mem_filter.mpr ⟨he,h⟩,link f a,Finset.mem_filter.mpr ⟨link_valid hp a,ha⟩,
      link f b,Finset.mem_filter.mpr ⟨link_valid hp b,hb⟩,ne a,ne b,
      (link_inj f).ne (by unfold a b; intro eq; have := congrArg Fin.val eq; dsimp at this; omega)⟩
  exact l.not_ge ((hs _).trans (cap_le ..))

end Matching
end LongCycles
