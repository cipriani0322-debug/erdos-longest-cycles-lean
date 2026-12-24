module
public import RootMax
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


theorem root_event (hk : 2 ≤ K) (x : Fin d → ℝ) (hx : ∀ i, x i ≤ K) (t : ℝ) :
    t ≤ frozen K x ↔ x ∈ threshold K t d := by
  have k : (2:ℝ) ≤ K := by exact_mod_cast hk
  have p : 0 ≤ top K x := floor_le ..
  have value (i : Fin d) : level K (x i) = max 0 (K+x i) := by
    rw [level,min_eq_right (by unfold M; linarith [hx i])]
  have lb (i : Fin d) : (K:ℝ)+x i ≤ level K (x i) := by rw [value]; exact le_max_right ..
  have choice : top K x = 0 ∨ ∃ i, top K x = level K (x i) := peak_cases ..
  constructor
  · intro ht
    have tk := ht.trans (frozen_le hk x)
    unfold frozen at ht
    refine ⟨tk,?_,?_⟩
    · by_cases h : t ≤ 1-K
      · exact Or.inl h
      right
      have b := base_le K x
      rcases choice with e | ⟨i,e⟩
      · linarith
      refine ⟨i,?_⟩
      rw [value] at e
      rcases le_total 0 ((K:ℝ)+x i) with hy|hy
      · rw [max_eq_right hy] at e; linarith
      · rw [max_eq_left hy] at e; linarith
    · intro i l hi hl
      change -t < x i at hi
      change -t < x l at hl
      by_contra ne
      have a := lb i
      have b := lb l
      rcases choice with e | ⟨r,e⟩
      · linarith [level_le K x i]
      by_cases ir : i = r
      · subst r; linarith [pair_le K x ne]
      · linarith [pair_le K x ir]
  · rintro ⟨tk,h1,h2⟩
    have b : 2*(K:ℝ)-1 ≤ K + top K x - t := by
      rcases h1 with e|⟨i,e⟩
      · linarith
      · linarith [lb i,level_le K x i]
    have aux (i : Fin d) (h : x i ≤ -t) : level K (x i) ≤ K-t := by
      rw [value]
      exact max_le (by linarith) (by linarith)
    apply le_sub_comm.mpr
    apply peak_le b
    rintro ⟨i,l⟩
    simp only [pair]
    split
    · linarith [level_le K x i]
    · rename_i ne
      by_cases h : x i ≤ -t
      · linarith [aux i h,level_le K x l]
      · have hh : x l ≤ -t := le_of_not_gt fun h' ↦ ne (h2 i l (lt_of_not_ge h) h')
        linarith [aux l hh,level_le K x i]
end Rec
end LongCycles
