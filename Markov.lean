module
public import Concentration
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

theorem upper_mgf {n : ℕ} {c B t z : ℝ} {Y : Graph n → ℝ}
    (hc : 0 ≤ c) (hn : c < n) (h : BoundedChange Y B) (ht : |t| * B ≤ 1) :
    (bin n c).real {G | z ≤ t*(Y G - ∫ J, Y J ∂bin n c)} ≤
      exp (n*c*(t*B)^2/2 - z) := by
  classical
  let g := fun G ↦ exp (t*(Y G - ∫ J, Y J ∂bin n c))
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := bin n c) (f := g)
    (Eventually.of_forall fun _ ↦ (exp_pos _).le) Integrable.of_finite (exp z)
  have e := product_mgf (density n c) Finset.univ h ht
  unfold avg at e
  rw [Finset.coe_univ, Finset.card_univ, Sym2.card_diagSet_compl, Fintype.card_fin,
      Nat.cast_choose_two, density_val hc hn] at e
  have np : (0:ℝ) < n := hc.trans_lt hn
  have ub : (∫ G, g G ∂bin n c) ≤ exp (n*c*(t*B)^2/2) := by
    apply e.trans
    apply exp_le_exp.mpr
    rw [show ((n:ℝ)*(n-1)/2)*(c/n*(t*B)^2) = (n-1)*c*(t*B)^2/2 by field_simp]
    linarith [mul_nonneg hc (sq_nonneg (t*B))]
  have sub : {G | z ≤ t*(Y G - ∫ J, Y J ∂bin n c)} ⊆ {G | exp z ≤ g G} :=
    fun _ hz ↦ exp_le_exp.mpr hz
  rw [exp_sub, le_div_iff₀ (exp_pos _), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) (exp_pos _).le).trans (hm.trans ub)

/-- The sparse bounded-difference estimate in Lemma 2.3. -/
theorem concentration {c B ε : ℝ} (hc : 0 ≤ c) (hb : 0 < B) (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, c < n → ∀ Y : Graph n → ℝ, BoundedChange Y B →
      (bin n c).real {G | ε*n < |Y G - ∫ J, Y J ∂bin n c|} ≤ 2*exp (-γ*n) := by
  let t := min (1/B) (ε/((c+1)*B^2))
  have tp : 0 < t := by unfold t; positivity
  have tb : t*B ≤ 1 := (le_div_iff₀ hb).mp (min_le_left ..)
  have tc : t*((c+1)*B^2) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < (c+1)*B^2)).mp (min_le_right ..)
  refine ⟨t*ε/2, by positivity, ?_⟩
  intro n hn Y h
  let z := t*(ε*n)
  have pos := upper_mgf (t := t) (z := z) hc hn h (by rwa [abs_of_pos tp])
  have neg := upper_mgf (t := -t) (z := z) hc hn h (by rwa [abs_neg,abs_of_pos tp])
  have aux : n*c*(t*B)^2/2 - z ≤ -(t*ε/2)*n := by
    unfold z
    have hh := mul_le_mul_of_nonneg_right tc (by positivity : 0 ≤ t*n)
    linarith [mul_nonneg (sq_nonneg (t*B)) (Nat.cast_nonneg (α := ℝ) n)]
  rw [neg_mul t B, neg_sq] at neg
  apply le_trans _ (show _ ≤ 2*exp (-(t*ε/2)*n) from
    (add_le_add (pos.trans (exp_le_exp.mpr aux)) (neg.trans (exp_le_exp.mpr aux))).trans_eq
      (two_mul _).symm)
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro G hg
  have hh := mul_le_mul_of_nonneg_left
    (show ε*n ≤ |Y G - ∫ J, Y J ∂bin n c| from le_of_lt hg) tp.le
  rw [← abs_of_pos tp, ← abs_mul, abs_of_pos tp, le_abs] at hh
  exact hh.imp_right (by simp only [Set.mem_ofPred_eq, neg_mul,z]; exact fun h ↦ h)


#print axioms concentration
end LongCycles
