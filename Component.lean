module
public import PackLower
public import Longest
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Matching
open scoped Classical
variable {n k K : ℕ} {G : Graph n} {H : Finset (Edge n)} {V : Finset (Fin n)}


theorem outsider {f : Fin k ↪ Fin n} (hp : Path (↑H : Graph n) f)
    (hm : k = P (↑H : Graph n)) (hk : 2 ≤ k) (hs : Fits H V)
    {e : Edge n} (he : e ∈ H) (no : e ∉ links f) (i : Fin k) (hi : f i ∈ e.val) :
    ∃ h : 3 ≤ k, e.val = s(f ⟨k-1,by omega⟩,f ⟨0,by omega⟩) := by
  have out := outer hp hs he no i hi
  have ex : ∃ y : Fin n, f i ≠ y ∧ e.val = s(f i,y) := by
    rw [endpoints,Sym2.mem_iff] at hi
    rcases hi with a|a
    · rw [a]
      exact ⟨_,diff e,endpoints e⟩
    · rw [a]
      exact ⟨_,(diff e).symm,(endpoints e).trans Sym2.eq_swap⟩
  obtain ⟨y,ne,eq⟩ := ex
  have adj' : adj (↑H : Graph n) (f i) y := ⟨e,he,eq⟩
  have mem : y ∈ verts f := by
    rcases out with h|h
    · rw [show i = ⟨0,by omega⟩ from Fin.ext h] at adj'
      exact maximal_left hp hm hk adj'
    · rw [show i = ⟨k-1,by omega⟩ from Fin.ext (by dsimp; omega)] at adj'
      exact maximal_right hp hm hk adj'
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
  have out' := outer hp hs he no j (by rw [eq]; exact Sym2.mem_mk_right ..)
  have ij : i ≠ j := fun e ↦ ne (congrArg f e)
  have endEq : e.val = s(f ⟨k-1,by omega⟩,f ⟨0,by omega⟩) := by
    rw [eq,Sym2.eq_iff]
    simp only [f.injective.eq_iff,Fin.ext_iff]
    omega
  refine ⟨?_,endEq⟩
  by_contra! lt
  let a : Fin (k-1) := ⟨0,by omega⟩
  apply no
  refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,Subtype.ext ?_⟩
  rw [endEq]
  simp only [link,Sym2.eq_iff]
  right
  have tk : k = 2 := by omega
  exact ⟨rfl,congrArg f (Fin.ext (by dsimp [a]; omega))⟩

def touched (f : Fin k ↪ Fin n) (H : Finset (Edge n)) :=
  H.filter (fun e ↦ ∃ i, f i ∈ e.val)

theorem interior (f : Fin k ↪ Fin n) (hp : Path (↑H : Graph n) f) :
    links f ⊆ touched f H := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_filter.mpr ⟨link_valid hp i,_,Sym2.mem_mk_left ..⟩

theorem component (K : ℕ) {f : Fin k ↪ Fin n} (hp : Path (↑H : Graph n) f)
    (hm : k = P (↑H : Graph n)) (hk : 2 ≤ k) (hs : Fits H V) :
    ∃ b : Block n, b.isValid (↑H : Graph n) ∧ b.support = verts f ∧
      gain K (touched f H) (verts f) =
        (b.len - (if b.closed = false then 2*(K:ℤ) else 0)) := by
  have sz : (links f).card = k-1 := by
    rw [links,Finset.card_image_of_injective _ (link_inj _),Finset.card_univ,Fintype.card_fin]
  have sz' : (verts f).card = k := by
    rw [verts,Finset.card_image_of_injective _ f.injective,Finset.card_univ,Fintype.card_fin]
  by_cases sub : touched f H ⊆ links f
  · refine ⟨⟨k,f,false⟩,⟨hk,hp⟩,rfl,?_⟩
    rw [gain,Finset.Subset.antisymm sub (interior f hp),sz,sz',
      Nat.cast_sub (by omega : 1 ≤ k)]
    simp only [Nat.cast_one,↓reduceIte]
    ring
  · obtain ⟨e,he,no⟩ := Finset.not_subset.mp sub
    obtain ⟨ha,i,hi⟩ := Finset.mem_filter.mp he
    obtain ⟨h3,eq⟩ := outsider hp hm hk hs ha no i hi
    have E : touched f H = insert e (links f) := by
      apply Finset.Subset.antisymm _ (Finset.insert_subset he (interior f hp))
      intro a h
      by_cases al : a ∈ links f
      · exact Finset.mem_insert_of_mem al
      obtain ⟨ah,j,hj⟩ := Finset.mem_filter.mp h
      obtain ⟨_,ea⟩ := outsider hp hm hk hs ah al j hj
      exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (ea.trans eq.symm)))
    have hc : Cycle (↑H : Graph n) f := ⟨hp,h3,e,ha,eq⟩
    refine ⟨⟨k,f,true⟩,⟨hk,hc⟩,rfl,?_⟩
    rw [gain,E,Finset.card_insert_of_notMem no,sz,Nat.sub_add_cancel (by omega),sz']
    simp only [Bool.true_eq_false,↓reduceIte]
    ring

