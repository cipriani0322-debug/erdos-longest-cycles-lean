module
public import LocalLimit
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Matching
open scoped Classical
variable {n k K : ℕ} {G : Graph n} {H : Finset (Edge n)} {V : Finset (Fin n)}


theorem pair_exists (s : Sym2 (Fin n)) : ∃ p : Fin n × Fin n, s = s(p.1,p.2) := by
  induction s using Sym2.ind with
  | _ a b => exact ⟨(a,b),rfl⟩

def pt (e : Edge n) := (pair_exists e.val).choose
def u (e : Edge n) := (pt e).1
def v (e : Edge n) := (pt e).2
theorem endpoints (e : Edge n) : e.val = s(u e,v e) := (pair_exists e.val).choose_spec
theorem diff (e : Edge n) : u e ≠ v e := by
  have h := e.property
  rw [Set.mem_compl_iff,Sym2.mem_diagSet,endpoints,Sym2.mk_isDiag_iff] at h
  exact h

def incident (H : Finset (Edge n)) (x : Fin n) := H.filter fun e ↦ x ∈ e.val
def deg (H : Finset (Edge n)) (x : Fin n) := (incident H x).card
def cap (V : Finset (Fin n)) (x : Fin n) : ℕ := if x ∈ V then 2 else 0
def Fits (H : Finset (Edge n)) (V : Finset (Fin n)) : Prop := ∀ x, deg H x ≤ cap V x

theorem cap_le (V : Finset (Fin n)) (x : Fin n) : cap V x ≤ 2 := by
  unfold cap; split <;> omega

theorem cover (h : Fits H V) {x : Fin n} {e : Edge n} (he : e ∈ H) (hx : x ∈ e.val) :
    x ∈ V := by
  have a : 0 < deg H x := Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hx⟩⟩
  by_contra no
  simpa [cap,no] using a.trans_le (h x)

theorem deg_mono {T : Finset (Edge n)} (sub : T ⊆ H) (x : Fin n) : deg T x ≤ deg H x :=
  Finset.card_le_card (Finset.filter_subset_filter _ sub)

theorem deg_insert {e : Edge n} (he : e ∉ H) (x : Fin n) :
    deg (insert e H) x = deg H x + if x ∈ e.val then 1 else 0 := by
  unfold deg incident
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun h ↦ he (Finset.mem_filter.mp h).1)]
  · simp


theorem adjacency_swap {a b : Fin n} : adj G a b → adj G b a := by
  rintro ⟨e,h,e'⟩
  exact ⟨e,h,e'.trans Sym2.eq_swap⟩

def verts (f : Fin k ↪ Fin n) := Finset.univ.image f
def links (f : Fin k ↪ Fin n) := Finset.univ.image (link f)

theorem link_valid {f : Fin k ↪ Fin n} (hp : Path G f) (i : Fin (k-1)) :
    link f i ∈ G := by
  obtain ⟨e,h,eq⟩ := hp i.val (by omega)
  exact (show e = link f i from Subtype.ext eq) ▸ h

theorem touches {f : Fin k ↪ Fin n} {x : Fin n} {e : Edge n} (h : e ∈ links f)
    (hx : x ∈ e.val) : x ∈ verts f := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  rcases Sym2.mem_iff.mp hx with hh|hh <;>
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hh.symm⟩

theorem in_links_iff {f : Fin k ↪ Fin n} {e : Edge n} {a : Fin k} (h : e ∈ links f)
    (hx : f a ∈ e.val) :
    ∃ i : Fin (k-1), link f i = e ∧ (a.val = i.val ∨ a.val = i.val+1) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  simp only [link,Sym2.mem_iff,f.injective.eq_iff] at hx
  exact ⟨i,rfl,hx.imp (congrArg Fin.val) (congrArg Fin.val)⟩

theorem deg_links (f : Fin k ↪ Fin n) (a : Fin k) :
    deg (links f) (f a) ≤ if a.val = 0 ∨ a.val+1 = k then 1 else 2 := by
  let S := Finset.univ.filter (fun i : Fin (k-1) ↦ a.val = i.val ∨ a.val = i.val+1)
  have sub : incident (links f) (f a) ⊆ S.image (link f) := by
    intro e he
    obtain ⟨h,hx⟩ := Finset.mem_filter.mp he
    obtain ⟨i,rfl,hi⟩ := in_links_iff h hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  apply le_trans (Finset.card_le_card sub)
  apply le_trans Finset.card_image_le
  split
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    omega
  · by_contra! lt
    obtain ⟨i,hi,j,hj,l,hl,ne,ne',ne''⟩ := Finset.two_lt_card.mp lt
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    have := (Finset.mem_filter.mp hl).2
    omega

def gain (K : ℕ) (H : Finset (Edge n)) (V : Finset (Fin n)) : ℤ :=
  2*(K:ℤ)*H.card - (2*K-1)*V.card

end Matching
end LongCycles
