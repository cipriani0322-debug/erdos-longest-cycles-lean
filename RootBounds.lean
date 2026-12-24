module
public import BranchCost
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


theorem cross_nn {a : Fin d → ℝ} (h : ∀ i, 0 ≤ a i) (p : Fin d × Fin d) :
    0 ≤ cross a p := by unfold cross; split; exact le_rfl; exact mul_nonneg (h _) (h _)

theorem sum_nn {a : Fin d → ℝ} (h : ∀ i, 0 ≤ a i) : 0 ≤ ∑ i, a i :=
  Finset.sum_nonneg fun i _ ↦ h i
theorem sum_ge {a : Fin d → ℝ} (h : ∀ i, 0 ≤ a i) (i : Fin d) : a i ≤ ∑ l, a l :=
  Finset.single_le_sum (fun t _ ↦ h t) (Finset.mem_univ i)

theorem single_ge {a : Fin d → ℝ} (h : ∀ i, 0 ≤ a i) : 1 ≤ singleSum a :=
  le_add_of_nonneg_right (sum_nn h)
theorem double_ge (K j : ℕ) {a : Fin d → ℝ} (h : ∀ i, 0 ≤ a i) :
    singleSum a + E j (2*(K:ℝ)-1) ≤ doubleSum K j a := by
  have p := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ cross_nn h i
  unfold singleSum doubleSum
  linarith [sum_nn h]

theorem double_both (K j : ℕ) {a : Fin d → ℝ} (h : ∀ i, 0 ≤ a i) {i l : Fin d} (ne : i ≠ l) :
    (1+a i)*(1+a l) ≤ doubleSum K j a := by
  have p : cross a (i,l) ≤ ∑ p, cross a p :=
    Finset.single_le_sum (fun p _ ↦ cross_nn h p) (Finset.mem_univ _)
  rw [show cross a (i,l) = a i * a l by simp [cross,ne]] at p
  unfold doubleSum
  linarith [sum_ge h i,sum_ge h l,posE j (2*(K:ℝ)-1)]

def C (d : ℕ) := 10+4*(d:ℝ)+4*d*d
theorem C_ge (d : ℕ) : 10 ≤ C d := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) d,sq_nonneg (d:ℝ)]

theorem num_bounds (K j : ℕ) (x : Fin d → ℝ) :
    let a := fun i ↦ z K j (x i)
    E j (top K x) ≤ C d * (2*singleSum a) ∧ 2*singleSum a ≤ C d * E j (top K x) := by
  let a := fun i ↦ z K j (x i)
  have nn (i) : 0 ≤ a i := (z_pos ..).le
  have s := single_ge nn
  constructor
  · apply le_trans (b := 3*singleSum a)
    · rcases (show top K x = 0 ∨ ∃ i, top K x = level K (x i) from peak_cases ..) with e|⟨i,e⟩
      · rw [e,zeroE]; linarith
      · rw [e]
        exact (z_compare K j (x i)).1.trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_ge nn i)) (by norm_num))
    · change _ ≤ C d * (2*singleSum a)
      nlinarith [C_ge d]
  · have h := geE j (show 0 ≤ top K x from floor_le ..)
    have hi (i : Fin d) : a i ≤ 2*E j (top K x) :=
      (z_compare K j (x i)).2.trans
        (mul_le_mul_of_nonneg_left (monoE j (level_le K x i)) (by norm_num))
    have s' := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hi i
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at s'
    change 2*singleSum a ≤ _
    unfold singleSum C
    linarith [mul_nonneg (sq_nonneg (d:ℝ)) (posE j (top K x)).le]


theorem den_bounds (j : ℕ) (hk : 2 ≤ K) (x : Fin d → ℝ) :
    let a := fun i ↦ z K j (x i)
    E j (bottom K x) ≤ C d * doubleSum K j a ∧ doubleSum K j a ≤ C d * E j (bottom K x) := by
  let a := fun i ↦ z K j (x i)
  have nn (i) : 0 ≤ a i := (z_pos ..).le
  have s := single_ge nn
  have dg := double_ge K j nn
  have dp : 0 < doubleSum K j a := by linarith [posE j (2*(K:ℝ)-1)]
  constructor
  · apply le_trans (b := 9*doubleSum K j a) _
      (mul_le_mul_of_nonneg_right (by linarith [C_ge d] : (9:ℝ) ≤ C d) dp.le)
    rcases (show bottom K x = 2*(K:ℝ)-1 ∨ ∃ i, bottom K x = pair K x i from
      peak_cases (2*(K:ℝ)-1) (pair K x)) with e|⟨⟨i,l⟩,e⟩
    · rw [e]; linarith
    rw [e,pair]
    dsimp only
    split
    · have t : E j (level K (x i)) ≤ 3*(1+a i) := (z_compare ..).1
      unfold singleSum at dg
      linarith [sum_ge nn i,posE j (2*(K:ℝ)-1),sum_nn nn]
    · rename_i ne
      rw [addE]
      have t : E j (level K (x i)) * E j (level K (x l)) ≤ 3*(1+a i)*(3*(1+a l)) :=
        mul_le_mul (z_compare ..).1 (z_compare ..).1 (posE ..).le (by have := nn i; positivity)
      linarith [double_both K j nn ne]
  · have k : (2:ℝ) ≤ K := by exact_mod_cast hk
    have h := geE j (show 0 ≤ bottom K x by linarith [base_le K x])
    have hi (i : Fin d) : a i ≤ 2*E j (bottom K x) :=
      (z_compare K j (x i)).2.trans
        (mul_le_mul_of_nonneg_left (monoE j (single_le K x i)) (by norm_num))
    have h2 (p : Fin d × Fin d) : cross a p ≤ 4*E j (bottom K x) := by
      unfold cross
      split
      · linarith
      · rename_i ne
        have t := monoE j (pair_le K x ne)
        rw [addE] at t
        have ub : a p.1 * a p.2 ≤ 2*E j (level K (x p.1)) * (2*E j (level K (x p.2))) :=
          mul_le_mul (z_compare ..).2 (z_compare ..).2 (nn _) (by unfold E; positivity)
        linarith
    have s' := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hi i
    have t' := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h2 i
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul] at s' t'
    change doubleSum K j a ≤ _
    unfold doubleSum C
    linarith [monoE j (base_le K x)]

end Rec
end LongCycles
