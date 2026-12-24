module
public import PoissonPass
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


theorem double_upper {a : Fin d → ℝ} (h : ∀ i, 0 ≤ a i) (K j : ℕ) :
    doubleSum K j a ≤ singleSum a * (1+E j (2*(K:ℝ)-1)+∑ i, a i) := by
  have sub : (∑ p, cross a p) ≤ (∑ i, a i)*(∑ i, a i) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    simp only [cross]
    split
    · exact mul_nonneg (h i) (h l)
    · exact le_rfl
  unfold singleSum doubleSum
  linarith [mul_nonneg (sum_nn h) (posE j (2*(K:ℝ)-1)).le]

theorem warm_support (K j : ℕ) (x : Fin d → ℝ) : warm K j x ∈ bounded_root K d := by
  let a := fun i ↦ z K j (x i)
  have nn (i) : 0 ≤ a i := (z_pos ..).le
  have p : 0 < singleSum a := lt_of_lt_of_le zero_lt_one (single_ge nn)
  have q : 0 < doubleSum K j a := denom_pos K j x
  have b : 1 ≤ temp j := by unfold temp; simp
  have bp := temp_pos j
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ z_cap K j (x i)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at s
  have ub : doubleSum K j a ≤ singleSum a * (((d:ℝ)+2)*E j (K+M K)) := by
    apply (double_upper nn K j).trans
    apply mul_le_mul_of_nonneg_left _ p.le
    have hh := monoE j (show 2*(K:ℝ)-1 ≤ K+M K by unfold M; linarith)
    have lb := geE j (by unfold M; positivity : 0 ≤ (K:ℝ)+M K)
    unfold a
    linarith
  have le : singleSum a ≤ doubleSum K j a :=
    (le_add_of_nonneg_right (posE _ _).le).trans (double_ge K j nn)
  have pos : 0 < (d:ℝ)+2 := by positivity
  have p2 : (0:ℝ) < 2 := by norm_num
  have up := log_le_log q ub
  rw [log_mul p.ne' (mul_pos pos (posE ..)).ne',log_mul pos.ne' (posE ..).ne',E,log_exp] at up
  have lp := log_nonneg (by linarith : (1:ℝ) ≤ d+2)
  change -(M K)-log (d+2:ℝ) ≤ K + (log (2*singleSum a)-log (doubleSum K j a))/temp j ∧
    K + (log (2*singleSum a)-log (doubleSum K j a))/temp j ≤ (K:ℝ)+1
  rw [log_mul p2.ne' p.ne']
  constructor
  · rw [← sub_le_iff_le_add',le_div_iff₀ bp]
    linarith [mul_le_mul_of_nonneg_right b lp,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  · rw [add_le_add_iff_left,div_le_iff₀ bp]
    linarith [log_le_log p le,log_le_sub_one_of_pos p2]

theorem degree_of_law {ν : ℕ → Prob} (hc : 0 ≤ c)
    (law : ∀ j, Law K j c (ν j)) : DegreeControl K c ν := by
  intro j d
  let S := bounded_root K d
  have m : MeasurableSet S := measurableSet_Icc
  let f := S.indicator (1 : ℝ → ℝ)
  have hm : Measurable f := measurable_const.indicator m
  have hf (x : ℝ) : f x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases p : x ∈ S <;> simp [f,p]
  have h := law j f hm hf
  have one (k : ℕ) (hk : k ∈ Finset.range d) : (∫ x, f (warm K j x) ∂iid (ν j) k) = 1 := by
    have hd : (k:ℝ)+2 ≤ d+2 := by gcongr; exact (Finset.mem_range.mp hk).le
    have sub : bounded_root K k ⊆ S := Set.Icc_subset_Icc
      (by linarith [log_le_log (by positivity) hd]) le_rfl
    have hh (x : Fin k → ℝ) : f (warm K j x) = 1 :=
      Set.indicator_of_mem (sub (warm_support _ _ _)) _
    simp_rw [hh]
    simp
  unfold Mix at h
  have e := h.summable.sum_le_tsum (Finset.range d) (fun k _ ↦
    mul_nonneg (wt_nn hc k) (integral_nonneg fun x ↦ (hf _).1))
  rw [h.tsum_eq,show (∫ x, f x ∂(ν j : Measure ℝ)) = _ from integral_indicator_one m] at e
  exact le_trans (Finset.sum_le_sum fun k hk ↦ by rw [one k hk,mul_one]) e
end Rec
end LongCycles
