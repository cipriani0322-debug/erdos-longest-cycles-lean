module
public import Short
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

open scoped Classical
variable {n m l T K : ℕ} {G : Graph n}

/-- Vertex-disjoint oriented paths of the same order. -/
structure Lines (G : Graph n) (l m : ℕ) where
  v : Fin m → (Fin l ↪ Fin n)
  path : ∀ i, Path G (v i)
  sep : ∀ i j x y, v i x = v j y → i = j

theorem Lines.size (p : Lines G l m) : m*l ≤ n := by
  have hi : Function.Injective (fun z : Fin m × Fin l ↦ p.v z.1 z.2) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change p.v i x = p.v j y at h
    have e := p.sep _ _ _ _ h
    subst j
    exact Prod.ext rfl ((p.v i).injective h)
  simpa using Fintype.card_le_of_injective _ hi

def posIn (b : Block n) (i : Fin (b.len / l)) (x : Fin l) : Fin b.len :=
  ⟨i.val*l+x.val, by
    have h := Nat.mul_le_mul_right l i.isLt
    rw [Nat.succ_mul] at h
    have := Nat.div_mul_le_self b.len l
    omega⟩

def part (b : Block n) (i : Fin (b.len/l)) : Fin l ↪ Fin n :=
  ⟨fun x ↦ b.vertices (posIn b i x), by
    intro x y h
    have := congrArg Fin.val (b.vertices.injective h)
    simp only [posIn, Nat.add_left_cancel_iff] at this
    exact Fin.ext this⟩

theorem part_path {b : Block n} (hb : b.isValid G) (i : Fin (b.len/l)) :
    Path G (part b i) := by
  intro j hj
  have h := (posIn b i ⟨j+1,hj⟩).isLt
  exact valid_path hb (i.val*l+j) (by simpa [posIn, Nat.add_assoc] using h)

theorem part_sep {S : Finset (Block n)} (hs : Packing G S)
    (i j : Σ b : ↥S, Fin (b.val.len/l)) (x y : Fin l)
    (h : part i.1.val i.2 x = part j.1.val j.2 y) : i = j := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  change a.val.vertices (posIn a.val i x) = b.val.vertices (posIn b.val j y) at h
  by_cases e : a = b
  · subst b
    have eq := congrArg Fin.val (a.val.vertices.injective h)
    change i.val*l+x.val = j.val*l+y.val at eq
    have eij : i = j := by
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with hi | hi | hi
      · have hh := Nat.mul_le_mul_right l hi
        rw [Nat.succ_mul] at hh
        omega
      · exact hi
      · have hh := Nat.mul_le_mul_right l hi
        rw [Nat.succ_mul] at hh
        omega
    rw [eij]
  · have dis := hs.2 a.property b.property (fun eq ↦ e (Subtype.ext eq))
    have m1 : a.val.vertices (posIn a.val i x) ∈ a.val.support :=
      Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    have m2 : a.val.vertices (posIn a.val i x) ∈ b.val.support :=
      Finset.mem_image.mpr ⟨_,Finset.mem_univ _,h.symm⟩
    exact (Finset.disjoint_left.mp dis m1 m2).elim


/-- No estimate for the number of short paths is needed: each remainder fits its penalty. -/
theorem extract_lines (G : Graph n) (l K Q : ℕ) (hl : 0 < l) (hk : l ≤ 2*K) :
    ∃ m : ℕ, Nonempty (Lines G l m) ∧
      Q*F K G ≤ Q*(m*l + short (Q*l) G) + n := by
  obtain ⟨S,hs,hF⟩ := F_attained K G
  let V := Σ b : ↥S, Fin (b.val.len/l)
  let e := (Fintype.equivFin V).symm
  let p : Lines G l (Fintype.card V) := {
    v := fun i ↦ part (e i).1.val (e i).2
    path := fun i ↦ part_path (hs.1 _ (e i).1.property) _
    sep := fun i j x y h ↦ e.injective (part_sep hs (e i) (e j) x y h)
  }
  refine ⟨_,⟨p⟩,?_⟩
  have cm : Fintype.card V = ∑ b ∈ S, b.len / l := by
    unfold V
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort S (fun b : Block n ↦ b.len/l)
  let small := fun b : Block n ↦ b.closed = true ∧ b.len ≤ Q*l
  have sh : ShortPack (Q*l) G (S.filter small) :=
    ⟨⟨fun b hb ↦ hs.1 b (Finset.mem_filter.mp hb).1,
        hs.2.subset (fun _ hb ↦ (Finset.mem_filter.mp hb).1)⟩,
      fun _ hb ↦ (Finset.mem_filter.mp hb).2⟩
  have count (b : Block n) (_ : b ∈ S) :
      Q*b.len ≤ Q*(b.len/l*l + (if small b then b.len else 0) +
        (if b.closed = false then 2*K else 0)) + b.len := by
    have div : b.len / l * l + b.len % l = b.len := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    have rem := Nat.mod_lt b.len hl
    by_cases isSmall : small b
    · rw [ite_eq_left isSmall]
      exact le_trans (Nat.mul_le_mul_left Q (by omega)) (Nat.le_add_right ..)
    rw [ite_eq_right isSmall]
    by_cases hc : b.closed = false
    · rw [ite_eq_left hc]
      exact le_trans (Nat.mul_le_mul_left Q (by omega)) (Nat.le_add_right ..)
    rw [ite_eq_right hc,add_zero,add_zero]
    have ll : Q*l < b.len := by
      by_contra! h
      exact isSmall ⟨by simpa using hc,h⟩
    have neq := congrArg (fun z ↦ Q*z) div
    simp only [Nat.mul_add] at neq
    have := Nat.mul_le_mul_left Q rem.le
    omega
  have total := Finset.sum_le_sum count
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_filter,Finset.sum_const,smul_eq_mul] at total
  rw [← hF,score,cm,Nat.mul_sub, Nat.sub_le_iff_le_add]
  have hshort := Nat.mul_le_mul_left Q (short_le sh)
  rw [mul_comm (2*K) (Finset.card _)]
  simp only [Nat.mul_add] at total ⊢
  simp only [small] at total hshort
  rw [Finset.sum_filter] at hshort
  have rearrange (x : ℕ) : 2*(x*K) = x*(2*K) := by ring
  simp only [rearrange] at total
  have := packing_bound hs
  omega

end LongCycles
