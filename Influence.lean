module
public import TreeReduction
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


variable {a b : Fin d → ℝ} {r : ℝ}

def S (a : Fin d → ℝ) := ∑ i, a i
def P2 (a : Fin d → ℝ) := ∑ p, cross a p

theorem pair_sum (a : Fin d → ℝ) : P2 a = ∑ i, (S a-a i)*a i := by
  rw [P2,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [S,← Finset.sum_erase_eq_sub (Finset.mem_univ i),Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
  · apply Finset.sum_congr rfl
    intro l hl
    have e := (Finset.mem_erase.mp hl).1.symm
    simp [cross,e,mul_comm]
  · intro l hl no
    have eq : l = i := by by_contra e; exact no (Finset.mem_erase.mpr ⟨e,hl⟩)
    simp [cross,eq]

theorem remainder (a : Fin d → ℝ) (i : Fin d) :
    S a-a i = ∑ l ∈ Finset.univ.erase i, a l :=
  (Finset.sum_erase_eq_sub (Finset.mem_univ i)).symm

theorem omit_le (h : ∀ i, b i ≤ r*a i) (i : Fin d) :
    S b-b i ≤ r*(S a-a i) := by
  rw [remainder,remainder,Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ h l

theorem cubic (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, b i ≤ r*a i) : S a * P2 b ≤ r * (S b * P2 a) := by
  rw [pair_sum,pair_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have p : 0 ≤ S a-a i := sub_nonneg.mpr (sum_ge ha i)
  have q : 0 ≤ S b-b i := sub_nonneg.mpr (sum_ge hb i)
  linarith only [mul_le_mul_of_nonneg_left (h i) (mul_nonneg p q),
    mul_le_mul_of_nonneg_left (omit_le h i) (mul_nonneg (ha i) (hb i))]

theorem quadratic (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hr : 1 ≤ r) (h : ∀ i, b i ≤ r*a i) :
    P2 b ≤ r*P2 a + (r-1)*(S a*S b) := by
  rw [pair_sum,pair_sum,Finset.mul_sum]
  have eq : (r-1)*(S a * S b) = ∑ i, (r-1)*(S a*b i) := by
    conv => lhs; rw [S,S,Finset.mul_sum,Finset.mul_sum]
    rfl
  rw [eq,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have p : 0 ≤ S a-a i := sub_nonneg.mpr (sum_ge ha i)
  linarith only [mul_le_mul_of_nonneg_left (h i) p,
    mul_le_mul_of_nonneg_right (omit_le h i) (hb i),
    mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg (ha i) (hb i))]

theorem ratio_poly (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hr : 1 ≤ r) (h : ∀ i, b i ≤ r*a i) (g : ∀ i, a i ≤ r*b i) {B : ℝ} (p : 0 ≤ B) :
    (1+S a)*(1+B+2*S b+P2 b) ≤ r*((1+S b)*(1+B+2*S a+P2 a)) := by
  have l : S b ≤ r*S a := by
    rw [S,S,Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ h i
  have u : S a ≤ r*S b := by
    rw [S,S,Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ g i
  linarith only [cubic ha hb h,quadratic ha hb hr h,l,u,hr,
    mul_le_mul_of_nonneg_right u p, mul_le_mul_of_nonneg_right hr p,
    mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg (show 0 ≤ S a from sum_nn ha) (show 0 ≤ S b from sum_nn hb))]

end Rec
end LongCycles
