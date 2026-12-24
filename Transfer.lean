module
public import Coupling
public import Atom
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

universe u
theorem slice_prob (n : ℕ) (c : ℝ) :
    (bin n c).real (slice n c) = weight (n.choose 2) (density n c) (size n c) := by
  have h := map_ncard_setBernoulli_real_singleton
    (Set.toFinite (Set.univ : Set (Edge n))) (density n c) (size n c)
  rw [edgeCount, measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at h
  change (bin n c).real (slice n c) = _ at h
  rw [h, weight]
  ring

/-- Lower bound for the exact target edge count. The loss is polynomial in n. -/
theorem slice_lower {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hn : 2*c + 2 < n) :
    1 ≤ ((n.choose 2 : ℝ)+1) * exp c * (bin n c).real (slice n c) := by
  have np : (0:ℝ) < n := by linarith
  rw [slice_prob, density_val hc (by linarith)]
  rcases hc.eq_or_lt with rfl | hp
  · simp [size, weight]
  let N := n.choose 2
  let m := size n c
  have hn' : (N:ℝ) = n * ((n:ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  have hm : (m:ℝ) ≤ c*n/2 := Nat.floor_le (by positivity)
  have hu : c*n/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have mn : m ≤ N := by
    have hh : (m:ℝ) ≤ N := by nlinarith [mul_pos np (show 0 < n-1-c by linarith)]
    exact_mod_cast hh
  have he : ((N:ℝ)+1)*(c/n) ≤ (m:ℝ)+1 := by
    apply le_trans _ hu.le
    rw [hn']
    field_simp
    nlinarith
  have low (k : ℕ) (hk : k < m) :
      ((k:ℝ)+1)*(1-c/n) ≤ (1+2/(n:ℝ))*(((N:ℝ)-k)*(c/n)) := by
    have km : (k:ℝ)+1 ≤ m := by exact_mod_cast hk
    have aux : c*n/4 ≤ ((N:ℝ)-k)*(c/n) := by
      rw [hn']
      field_simp
      nlinarith [mul_pos np (show 0 < n-2-2*c by linarith)]
    have h1 : c/2 ≤ 2/(n:ℝ) * (((N:ℝ)-k)*(c/n)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ 2/(n:ℝ)))
      field_simp
      linarith
    have h2 : (N:ℝ)*(c/n) = c*n/2-c/2 := by rw [hn']; field_simp
    rw [add_mul (1:ℝ) (2/(n:ℝ)), one_mul]
    linarith [show 0 < c/(n:ℝ) by positivity]
  have h := weight_lower (by positivity : 0 < c/(n:ℝ))
    ((div_lt_one np).mpr (by linarith)) mn (by positivity) he low
  have hw : 0 ≤ weight N (c/n) m := by
    unfold weight
    have hx : 0 < 1 - c/(n:ℝ) := sub_pos.mpr ((div_lt_one np).mpr (by linarith))
    positivity
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hw
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  field_simp
  linarith

theorem slice_pos {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hn : 2*c + 2 < n) :
    0 < (bin n c).real (slice n c) := by
  by_contra! h
  have H := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ ((n.choose 2 : ℝ)+1)*exp c by positivity) h
  linarith [slice_lower hc hn]

theorem fixed_real {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hn : 2*c + 2 < n) (S : Set (Graph n)) :
    (fixed n c).real S = (bin n c).real (slice n c ∩ S) / (bin n c).real (slice n c) := by
  have h : bin n c (slice n c) ≠ 0 := by
    intro e
    have a := slice_pos hc hn
    simp [measureReal_def,e] at a
  rw [fixed, ite_eq_right h, measureReal_def, cond_apply (Set.toFinite _).measurableSet,
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def, measureReal_def]


/-- Characterization independent of conditional-probability notation. -/
theorem fixed_uniform {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hn : 2*c + 2 < n) (G : Graph n) :
    (fixed n c).real {G} =
      if G.ncard = size n c then ((n.choose 2).choose (size n c) : ℝ)⁻¹ else 0 := by
  rw [fixed_real hc hn]
  by_cases hg : G.ncard = size n c
  · rw [ite_eq_left hg, Set.inter_singleton_of_mem (show G ∈ slice n c from hg)]
    have h := slice_pos hc hn
    rw [slice_prob, weight] at h ⊢
    rw [bin, setBernoulli_real_singleton _ (Set.subset_univ G) (Set.toFinite _),
        Set.ncard_sdiff' (Set.subset_univ G) (Set.toFinite _), edgeCount, hg]
    have hnz := (mul_ne_zero_iff.mp h.ne')
    rw [div_mul_eq_div_div, div_self hnz.1, one_div]
  · have h : G ∉ slice n c := hg
    rw [ite_eq_right hg, Set.inter_singleton_of_notMem h]
    simp

theorem TailControl.uniform {c x : ℝ} (hc : 0 ≤ c) (h : TailControl c x) :
    Both.{u} (fun n ↦ fixed n c) x := by
  apply conv_of_summable
  intro ε he
  apply Summable.of_norm_bounded_eventually ((h ε he).mul_left (exp c))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*c+2))]
    with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, fixed_real hc hn,
      div_le_iff₀ (slice_pos hc hn)]
  apply le_trans (measureReal_mono Set.inter_subset_right)
  have a := le_mul_of_one_le_right (measureReal_nonneg (μ := bin n c) (s := Bad n x ε))
    (slice_lower hc hn)
  exact a.trans_eq (by ring)

end LongCycles
