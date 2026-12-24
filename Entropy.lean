module
public import Response
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

open scoped Classical
variable {n : ℕ}

theorem expected_edges {c : ℝ} (hc : 0 ≤ c) (hn : c < n) :
    (∫ G, (G.ncard : ℝ) ∂bin n c) = ((n:ℝ)-1)*c/2 := by
  have np := hc.trans_lt hn
  let ind := fun e : Edge n ↦ {G | e ∈ G}.indicator (1 : Graph n → ℝ)
  have count (G : Graph n) : (G.ncard:ℝ) = ∑ e, ind e G := by
    rw [Set.ncard, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
    simp only [ind,Set.indicator,Pi.one_apply,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext e
    simp
  have one (e : Edge n) : (∫ G, ind e G ∂bin n c) = c/n := by
    unfold ind
    rw [integral_indicator_one (Set.toFinite _).measurableSet]
    simpa [bin,density_val hc hn] using subset_prob {e} (density n c)
  simp_rw [count]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp only [one,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Sym2.card_diagSet_compl,
    Fintype.card_fin,Nat.cast_choose_two]
  field_simp

def temp (j : ℕ) := (j:ℝ)+1
theorem temp_pos (j : ℕ) : 0 < temp j := by unfold temp; positivity

/-- Normalized energy of a finite state sum. The maximum is attained by a configuration
of score X and there are at most 2^m configurations. -/
theorem log_sum_bound {α : Type} [Fintype α] (w : α → ℝ) {X β : ℝ} {m : ℕ}
    (hb : 0 < β) (hm : Fintype.card α ≤ 2^m) (h : ∀ a, w a ≤ X) (ha : ∃ a, w a = X) :
    let y := log (∑ a, exp (β*w a))/β
    X ≤ y ∧ y ≤ X + m*(log 2/β) := by
  obtain ⟨a,he⟩ := ha
  have low : exp (β*X) ≤ ∑ i, exp (β*w i) := by
    rw [← he]
    exact Finset.single_le_sum (f := fun i ↦ exp (β*w i)) (fun _ _ ↦ (exp_pos _).le)
      (Finset.mem_univ a)
  have up : (∑ i, exp (β*w i)) ≤ 2^m*exp (β*X) := by
    apply le_trans (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h i) hb.le)))
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (exp_pos _).le
  have l := log_le_log (exp_pos _) low
  have u := log_le_log ((exp_pos _).trans_le low) up
  rw [log_exp] at l
  rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp] at u
  dsimp
  constructor
  · exact (le_div_iff₀ hb).mpr (by linarith)
  · apply (div_le_iff₀ hb).mpr
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hb.ne']
    linarith

def entropy (c : ℝ) (j : ℕ) := (1+5*c/2)*(log 2/temp j)

theorem entropy_zero (c : ℝ) : Tendsto (entropy c) atTop (𝓝 0) := by
  have cv : Tendsto temp atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ ↦ (j:ℝ)) (fun _ ↦ by unfold temp; linarith)
      tendsto_natCast_atTop_atTop
  unfold entropy
  simpa using (cv.const_div_atTop (log 2)).const_mul (1+5*c/2)


theorem entropy_mean {i j : ℕ} {Y : Graph n → ℝ}
    (h : ∀ G, (F (i+2) G:ℝ) ≤ Y G ∧
      Y G ≤ F (i+2) G + (n+5*(G.ncard:ℝ))*(log 2/temp j))
    {c : ℝ} (hc : 0 ≤ c) (hn : c < n) :
    |normalized Y c - meanF i n c| ≤ entropy c j := by
  have np := hc.trans_lt hn
  unfold normalized meanF entropy
  have low := integral_mono (μ := bin n c) (f := fun G ↦ (F (i+2) G:ℝ)) (g := Y)
    Integrable.of_finite Integrable.of_finite (fun G ↦ (h G).1)
  have up := integral_mono (μ := bin n c) (f := Y)
    (g := fun G ↦ (F (i+2) G:ℝ) + (n+5*(G.ncard:ℝ))*(log 2/temp j))
    Integrable.of_finite Integrable.of_finite (fun G ↦ (h G).2)
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_mul_const,
    integral_add (integrable_const _) Integrable.of_finite,integral_const,probReal_univ,
    one_smul,integral_const_mul,expected_edges hc hn] at up
  rw [← sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr low) np.le),div_le_iff₀ np]
  have nn := mul_nonneg hc (div_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    (temp_pos j).le)
  linarith

end LongCycles
