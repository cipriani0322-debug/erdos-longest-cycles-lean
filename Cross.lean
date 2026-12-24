module
public import Splice
public import Sprinkle
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

namespace Lines

variable {n l m t r : ℕ} {G : Graph n}

theorem end_ne (p : Lines G l m) (h : 2*t ≤ l) (i j : Fin m) (x y : Fin t) :
    p.exitV h i x ≠ p.ent h j y := by
  intro eq
  have e := p.sep _ _ _ _ eq
  subst j
  have h' := congrArg Fin.val ((p.v i).injective eq)
  change l-t+x.val = y.val at h'
  omega

def bridge (p : Lines G l m) (h : 2*t ≤ l) (A B : Finset (Fin m))
    (z : (↥A × Fin t) × (↥B × Fin t)) : Edge n :=
  ⟨s(p.exitV h z.1.1 z.1.2,p.ent h z.2.1 z.2.2), by
    simp only [Set.mem_compl_iff,Sym2.mem_diagSet,Sym2.mk_isDiag_iff]
    exact p.end_ne h _ _ _ _⟩

theorem bridge_inj (p : Lines G l m) (h : 2*t ≤ l) (A B : Finset (Fin m)) :
    Function.Injective (p.bridge h A B) := by
  rintro ⟨⟨a,x⟩,⟨b,y⟩⟩ ⟨⟨a',x'⟩,⟨b',y'⟩⟩ e
  have eq := congrArg Subtype.val e
  simp only [bridge,Sym2.eq_iff] at eq
  rcases eq with ⟨ea,eb⟩|⟨ex,_⟩
  · have ha : a = a' := Subtype.ext (p.sep _ _ _ _ ea)
    have hb : b = b' := Subtype.ext (p.sep _ _ _ _ eb)
    subst a'
    subst b'
    have hx : x = x' := by
      have hh := congrArg Fin.val ((p.v a).injective ea)
      change l-t+x.val = l-t+x'.val at hh
      exact Fin.ext (Nat.add_left_cancel hh)
    have hy : y = y' := Fin.ext (congrArg (@Fin.val l) ((p.v b).injective eb))
    rw [hx,hy]
  · exact (p.end_ne h _ _ _ _ ex).elim

def missed (p : Lines G l m) (h : 2*t ≤ l) (r : ℕ)
    (ab : Finset (Fin m) × Finset (Fin m)) : Set (Graph n) :=
  {J | ab.1.card = r ∧ ab.2.card = r ∧ ∀ i ∈ ab.1, ∀ j ∈ ab.2, ¬p.Arc h J i j}

theorem missed_bound (p : Lines G l m) (h : 2*t ≤ l) (r : ℕ)
    (ab : Finset (Fin m) × Finset (Fin m)) (d : ℝ) :
    (bin n d).real (p.missed h r ab) ≤ (1-(density n d:ℝ))^((r*t)*(r*t)) := by
  classical
  rcases ab with ⟨A,B⟩
  by_cases he : (p.missed h r (A,B)).Nonempty
  · obtain ⟨J,hA,hB,_⟩ := he
    change A.card = r at hA
    change B.card = r at hB
    let S := Finset.univ.image (p.bridge h A B)
    have card : S.card = r*t*(r*t) := by
      unfold S
      rw [Finset.card_image_of_injective _ (p.bridge_inj h A B),Finset.card_univ]
      simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,hA,hB]
    rw [← card, ← missing_prob S]
    refine measureReal_mono ?_
    rintro H ⟨_,_,no⟩ e he hm
    obtain ⟨⟨⟨i,x⟩,⟨j,y⟩⟩,_,rfl⟩ := Finset.mem_image.mp he
    exact no i.val i.property j.val j.property ⟨x,y,_,hm,rfl⟩
  rw [Set.not_nonempty_iff_eq_empty.mp he,measureReal_empty]
  exact pow_nonneg (sub_nonneg.mpr (density n d).property.2) _

theorem crossing_bound (p : Lines G l m) (h : 2*t ≤ l) (r : ℕ) (d : ℝ) :
    (bin n d).real {J | ¬ErdosAudit.Crossing (p.Arc h J) r} ≤
      (4:ℝ)^m * (1-(density n d:ℝ))^((r*t)*(r*t)) := by
  classical
  have sub : {J | ¬ErdosAudit.Crossing (p.Arc h J) r} ⊆ ⋃ ab, p.missed h r ab := by
    intro J hJ
    change ¬ErdosAudit.Crossing (p.Arc h J) r at hJ
    unfold ErdosAudit.Crossing at hJ
    push Not at hJ
    obtain ⟨A,B,ha,hb,_,no⟩ := hJ
    exact Set.mem_iUnion.mpr ⟨(A,B),ha,hb,no⟩
  apply le_trans (measureReal_mono sub)
  apply le_trans (measureReal_iUnion_fintype_le _)
  apply le_trans (Finset.sum_le_sum fun ab _ ↦ p.missed_bound h r ab d)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

end Lines
end LongCycles
