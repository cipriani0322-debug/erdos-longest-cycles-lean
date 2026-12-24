module
public import Conclusion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

/-- A component with its vertices in path or cyclic order. -/
structure Block (n : ℕ) where
  len : ℕ
  vertices : Fin len ↪ Fin n
  closed : Bool

namespace Block
variable {n : ℕ}

def support (b : Block n) : Finset (Fin n) := Finset.univ.image b.vertices

def isValid (b : Block n) (G : Graph n) : Prop :=
  2 ≤ b.len ∧ if b.closed then Cycle G b.vertices else Path G b.vertices

theorem card (b : Block n) : b.support.card = b.len := by
  rw [support, Finset.card_image_of_injective _ b.vertices.injective,
    Finset.card_univ, Fintype.card_fin]

end Block

variable {n K J : ℕ}

def Packing (G : Graph n) (S : Finset (Block n)) : Prop :=
  (∀ b ∈ S, b.isValid G) ∧ (↑S : Set (Block n)).PairwiseDisjoint Block.support

def score (K : ℕ) (S : Finset (Block n)) : ℕ :=
  (∑ b ∈ S, b.len) - 2*K*(S.filter (fun b ↦ b.closed = false)).card

/-- The maximum in §2, encoded by its non-isolated components.
Truncating a negative total at zero is harmless since the empty packing scores zero. -/
def F (K : ℕ) (G : Graph n) := best n (fun q ↦ ∃ S, Packing G S ∧ score K S = q)

theorem packing_bound {G : Graph n} {S : Finset (Block n)} (hs : Packing G S) :
    (∑ b ∈ S, b.len) ≤ n := by
  have h := Finset.card_le_univ (S.biUnion Block.support)
  simpa only [Finset.card_biUnion hs.2, Block.card, Fintype.card_fin] using h

theorem F_ge {G : Graph n} {S : Finset (Block n)} (hs : Packing G S) :
    score K S ≤ F K G := by
  apply best_ge (le_trans (Nat.sub_le _ _) (packing_bound hs))
  exact ⟨S,hs,rfl⟩

theorem F_le (G : Graph n) : F K G ≤ n := (best_spec n _).1

theorem F_attained (K : ℕ) (G : Graph n) :
    ∃ S, Packing G S ∧ score K S = F K G := by
  rcases Nat.eq_zero_or_pos (F K G) with h | h
  · exact ⟨∅, by simp [Packing], by simp [score,h]⟩
  · exact (best_spec n (fun q ↦ ∃ S, Packing G S ∧ score K S = q)).2 h

theorem F_antitone (G : Graph n) (h : K ≤ J) : F J G ≤ F K G := by
  obtain ⟨S,hS,hs⟩ := F_attained J G
  rw [← hs]
  apply le_trans _ (F_ge (K := K) hS)
  unfold score
  exact Nat.sub_le_sub_left (by gcongr) _

theorem F_mono {G H : Graph n} (h : G ⊆ H) : F K G ≤ F K H := by
  obtain ⟨S,hS,hs⟩ := F_attained K G
  rw [← hs]
  apply F_ge
  have edge {a b} : adj G a b → adj H a b := by
    rintro ⟨e,he,eq⟩
    exact ⟨e,h he,eq⟩
  refine ⟨fun b hb ↦ ?_,hS.2⟩
  obtain ⟨hl,hb'⟩ := hS.1 b hb
  refine ⟨hl,?_⟩
  by_cases hcl : b.closed = true
  · rw [ite_eq_left hcl] at hb' ⊢
    obtain ⟨p,hc,ed⟩ := hb'
    exact ⟨fun i hi ↦ edge (p i hi),hc,edge ed⟩
  · rw [ite_eq_right hcl] at hb' ⊢
    exact fun i hi ↦ edge (hb' i hi)

theorem path_F (G : Graph n) (hk : 2 ≤ K) : P G ≤ F K G + 2*K := by
  by_cases h : 2 ≤ P G
  · obtain ⟨v,hv⟩ := path_prefix G (by omega : 0 < P G) le_rfl
    let b : Block n := ⟨P G,v,false⟩
    have hb : b.isValid G := ⟨h,hv⟩
    have hs : Packing G {b} := by simp [Packing,hb]
    have hh := F_ge (K := K) hs
    simp [score,Finset.filter_singleton,b] at hh
    omega
  · omega

theorem cycle_F (G : Graph n) : L G ≤ F K G := by
  rcases Nat.eq_zero_or_pos (L G) with h | h
  · omega
  have hv := (best_spec n (fun k ↦ ∃ v : Fin k ↪ Fin n, Cycle G v)).2 h
  obtain ⟨v,hv⟩ := hv
  let b : Block n := ⟨L G,v,true⟩
  have hb : b.isValid G := ⟨le_trans (by decide : 2 ≤ 3) hv.2.choose,hv⟩
  have hs : Packing G {b} := by simp [Packing,hb]
  simpa [score,Finset.filter_singleton,b,L] using F_ge (K := K) hs


/-- Expected normalized penalty maximum at K = i + 2. -/
def meanF (i n : ℕ) (c : ℝ) : ℝ :=
  (∫ G, (F (i+2) G : ℝ) ∂bin n c) / n

theorem meanF_nonneg (i n : ℕ) (c : ℝ) : 0 ≤ meanF i n c :=
  div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem meanF_anti (n : ℕ) (c : ℝ) : Antitone fun i ↦ meanF i n c := by
  intro i j h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact integral_mono Integrable.of_finite Integrable.of_finite
    (fun G ↦ Nat.cast_le.mpr (F_antitone G (Nat.add_le_add_right h 2)))

end LongCycles
