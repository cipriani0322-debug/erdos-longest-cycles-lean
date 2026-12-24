module
public import Penalty
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

open scoped Classical
variable {n k K : ℕ} {G : Graph n} {S : Finset (Block n)}

def raw (K : ℕ) (S : Finset (Block n)) : ℤ :=
  ((∑ b ∈ S, b.len):ℕ) - (↑(2*K*(S.filter (fun b ↦ b.closed = false)).card) : ℤ)

theorem raw_le (h : Packing G S) : raw K S ≤ (F K G : ℤ) := by
  have e := F_ge (K := K) h
  unfold raw
  unfold score at e
  omega

theorem append_path (hs : Packing G S) (hk : 1 ≤ K)
    (v : Fin k ↪ Fin n) (hp : Path G v)
    (hj : ∀ b ∈ S, ∀ i, v i ∉ b.support) :
    ∃ T, Packing G T ∧ raw K S + k ≤ raw K T + 2*K ∧
      ∀ b ∈ T, b ∈ S ∨ b = (⟨k,v,false⟩ : Block n) := by
  by_cases h : 2 ≤ k
  · let b : Block n := ⟨k,v,false⟩
    have hb : b.isValid G := ⟨h,hp⟩
    have hnot : b ∉ S := by
      intro hmem
      let i : Fin k := ⟨0, by omega⟩
      exact hj b hmem i (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hd (a : Block n) (ha : a ∈ S) : Disjoint b.support a.support := by
      apply Finset.disjoint_left.mpr
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hj a ha i
    refine ⟨insert b S, ⟨?_,?_⟩, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hb
      · exact hs.1 a ha
    · intro x hx y hy ne
      rcases Finset.mem_insert.mp hx with rfl|hx <;>
        rcases Finset.mem_insert.mp hy with rfl|hy
      · exact (ne rfl).elim
      · exact hd y hy
      · exact (hd x hx).symm
      · exact hs.2 hx hy ne
    · have nf : b ∉ S.filter (fun a ↦ a.closed = false) :=
        fun m ↦ hnot (Finset.mem_filter.mp m).1
      rw [raw, raw, Finset.sum_insert hnot, Finset.filter_insert,
        ite_eq_left (show b.closed = false by rfl), Finset.card_insert_of_notMem nf,
        Nat.mul_add, Nat.mul_one, show b.len = k by rfl]
      omega
    · intro a ha
      exact (Finset.mem_insert.mp ha).symm
  · exact ⟨S, hs, by omega, fun _ ha ↦ Or.inl ha⟩

theorem valid_path {b : Block n} (h : b.isValid G) : Path G b.vertices := by
  have e := h.2
  split at e
  · exact e.1
  · exact e

def contains (b : Block n) (e : Edge n) : Prop := ∀ x ∈ e.val, x ∈ b.support

theorem valid_away {b : Block n} {e : Edge n} (h : b.isValid (insert e G))
    (away : ¬contains b e) : b.isValid G := by
  have lift (i j) (a : adj (insert e G) (b.vertices i) (b.vertices j)) :
      adj G (b.vertices i) (b.vertices j) := by
    obtain ⟨z,hz,eq⟩ := a
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exfalso
      apply away
      intro x hx
      rw [eq, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    · exact ⟨z,hz,eq⟩
  have hp : Path G b.vertices := fun i hi ↦ lift _ _ (valid_path h i hi)
  refine ⟨h.1,?_⟩
  split
  · rename_i cl
    have a := h.2
    rw [ite_eq_left cl] at a
    obtain ⟨hl,back⟩ := a.2
    exact ⟨hp,hl,lift _ _ back⟩
  · exact hp

/-- A failed consecutive pair identifies the inserted edge exactly. -/
theorem lost_link {v : Fin k ↪ Fin n} {e : Edge n} (hp : Path (insert e G) v)
    (i : Fin (k-1)) (h : ¬adj G (v ⟨i.val, by omega⟩) (v ⟨i.val+1, by omega⟩)) :
    link v i = e := by
  obtain ⟨z,hz,eq⟩ := hp i.val (by omega)
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · exact Subtype.ext eq.symm
  · exact (h ⟨z,hz,eq⟩).elim


/-- Cutting at the unique missing edge leaves at most two paths. -/
theorem repair_path {e : Edge n} (hs : Packing G S) (hk : 1 ≤ K)
    (v : Fin k ↪ Fin n) (hp : Path (insert e G) v)
    (hj : ∀ b ∈ S, ∀ i, v i ∉ b.support) :
    raw K S + k ≤ (F K G : ℤ) + 4*K := by
  by_cases h : Path G v
  · obtain ⟨T,ht,hv,_⟩ := append_path hs hk v h hj
    have := raw_le (K := K) ht
    omega
  unfold Path at h
  push Not at h
  obtain ⟨i,hi,fail⟩ := h
  have lost := lost_link hp (⟨i,by omega⟩ : Fin (k-1)) fail
  have others (a : ℕ) (ha : a+1 < k) (ne : a ≠ i) :
      adj G (v ⟨a,by omega⟩) (v ⟨a+1,ha⟩) := by
    by_contra bad
    have l := lost_link hp (⟨a,by omega⟩ : Fin (k-1)) bad
    exact ne (congrArg Fin.val (link_inj v (l.trans lost.symm)))
  let u := (Fin.castLEEmb hi.le).trans v
  let offset : Fin (k-(i+1)) ↪ Fin k :=
    ⟨fun j ↦ ⟨i+1+j.val, by omega⟩, by
      intro x y h
      have hh := congrArg Fin.val h
      simp at hh
      exact Fin.ext hh⟩
  let w := offset.trans v
  have pu : Path G u := fun j hj ↦ others j (by omega) (by omega)
  have pw : Path G w := fun j hj ↦ others (i+1+j) (by omega) (by omega)
  obtain ⟨T,ht,hu,whereT⟩ := append_path hs hk u pu (fun b hb _ ↦ hj b hb _)
  have hw : ∀ b ∈ T, ∀ j, w j ∉ b.support := by
    intro b hb j
    rcases whereT b hb with old | rfl
    · exact hj b old _
    · intro hmem
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hmem
      have eq : (Fin.castLEEmb hi.le) x = offset j := v.injective hx
      have := congrArg Fin.val eq
      change x.val = i+1+j.val at this
      have xx : x.val < i+1 := x.isLt
      omega
  obtain ⟨U,hu',hw',_⟩ := append_path ht hk w pw hw
  have := raw_le (K := K) hu'
  omega

/-- A sufficient bounded-change estimate for the penalty maximum.
Opening a cycle before cutting it allows the looser constant 4K. -/
theorem edit_bound (hk : 1 ≤ K) (G : Graph n) (e : Edge n) :
    F K (insert e G) ≤ F K G + 4*K := by
  obtain ⟨T,hT,hF⟩ := F_attained K (insert e G)
  by_cases h : ∃ b ∈ T, contains b e
  · obtain ⟨b,hb,he⟩ := h
    let S := T.erase b
    have away (a : Block n) (ha : a ∈ S) : ¬contains a e := by
      have hr := Finset.mem_erase.mp ha
      have hd := hT.2 hr.2 hb hr.1
      intro hcontra
      have ex : ∃ x, x ∈ e.val := by
        induction e.val using Sym2.inductionOn with
        | _ x y => exact ⟨x,by simp⟩
      obtain ⟨x,hx⟩ := ex
      exact Finset.disjoint_left.mp hd (hcontra x hx) (he x hx)
    have hs : Packing G S := by
      refine ⟨fun a ha ↦ valid_away (hT.1 a (Finset.mem_of_mem_erase ha)) (away a ha), ?_⟩
      intro a ha z hz ne
      exact hT.2 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hz) ne
    have hj : ∀ a ∈ S, ∀ i, b.vertices i ∉ a.support := by
      intro a ha i
      have hr := Finset.mem_erase.mp ha
      exact Finset.disjoint_left.mp (hT.2 hb hr.2 hr.1.symm)
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hpath := repair_path hs hk b.vertices (valid_path (hT.1 b hb)) hj
    have hnot : b ∉ S := Finset.notMem_erase _ _
    have rawT : raw K T ≤ raw K S + b.len := by
      have ee : insert b S = T := Finset.insert_erase hb
      rw [← ee, raw, raw, Finset.sum_insert hnot, Finset.filter_insert]
      have nf : b ∉ S.filter (fun a ↦ a.closed = false) :=
        fun m ↦ hnot (Finset.mem_filter.mp m).1
      split
      · rw [Finset.card_insert_of_notMem nf, Nat.mul_add, Nat.mul_one]
        omega
      · omega
    rw [← hF]
    have a := rawT.trans hpath
    unfold raw at a
    unfold score
    omega
  · have hs : Packing G T :=
      ⟨fun a ha ↦ valid_away (hT.1 a ha) (fun h' ↦ h ⟨a,ha,h'⟩), hT.2⟩
    rw [← hF]
    exact le_trans (F_ge hs) (Nat.le_add_right ..)

#print axioms edit_bound
end LongCycles
