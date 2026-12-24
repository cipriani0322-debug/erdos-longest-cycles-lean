module
public import Sprinkle
public import Short
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

universe u

/-- Connecting lemma for a deterministic first graph satisfying a short-cycle cutoff.
This asks for a high-probability conversion of the entire penalized optimum, up to ε n. -/
def Connector : Prop :=
  ∀ a b ε : ℝ, 1 < a → a < b → 0 < ε →
    ∃ (i T : ℕ) (δ γ : ℝ), 3 ≤ T ∧ 0 < δ ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : Graph n, (short T G:ℝ) < δ*n →
        (second n a b).real {J | (L (G ∪ J):ℝ) < (F (i+2) G:ℝ) - ε*n} ≤ exp (-γ*n)

theorem phi_le {f : ℕ → ℝ → ℝ} (h : FixedLimits f) {a : ℝ} (ha : 1 < a) (i : ℕ) :
    phi f a ≤ f i a := by
  apply le_of_tendsto (penalty_limit h ha)
  filter_upwards [eventually_ge_atTop i] with j hij
  exact le_of_tendsto_of_tendsto (h j a ha).1 (h i a ha).1
    (Eventually.of_forall fun n ↦ meanF_anti n a hij)

theorem F_summable {f : ℕ → ℝ → ℝ} (h : FixedLimits f) {a ε : ℝ}
    (ha : 1 < a) (he : 0 < ε) (i : ℕ) :
    Summable fun n : ℕ ↦ ((n.choose 2:ℝ)+1) *
      (bin n a).real {G | ε*n < |(F (i+2) G:ℝ) - n*f i a|} := by
  obtain ⟨γ,hγ,hb⟩ := (h i a ha).2 ε he
  apply weighted_summable hγ (fun n ↦ measureReal_nonneg)
  filter_upwards [hb, eventually_large 2] with n hn hn2
  exact hn.trans (mul_le_mul_of_nonneg_right hn2.le (exp_pos _).le)


theorem joining_of_connector {f : ℕ → ℝ → ℝ} (h : FixedLimits f)
    (conn : Connector) : Joining f := by
  intro a b ha hab ε he
  have ep : 0 < ε/2 := by positivity
  obtain ⟨i,T,δ,γ,hT,hδ,hγ,hh⟩ := conn a b (ε/2) ha hab ep
  have sm := short_tail (by linarith : 0 ≤ a) hδ hT
  have sγ : Summable fun n : ℕ ↦ ((n.choose 2:ℝ)+1) * exp (-γ*n) := by
    apply weighted_summable hγ (fun n ↦ (exp_pos _).le)
    filter_upwards [eventually_large 1] with n hn
    exact le_mul_of_one_le_left (exp_pos _).le hn.le
  apply Summable.of_norm_bounded_eventually (((F_summable h ha ep i).add sm).add sγ)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_large b, hh] with n hn hs
  let S := {G : Graph n | ε/2*n < |(F (i+2) G:ℝ) - n*f i a|}
  let U := {G : Graph n | δ*n ≤ (short T G:ℝ)}
  let V := {G : Graph n | (L G:ℝ) < (phi f a - ε)*n}
  have np : (0:ℝ) < n := by linarith
  have aux : (bin n b).real V ≤ (bin n a).real (S ∪ U) + exp (-γ*n) := by
    apply conditional_failure (by linarith) hab hn (exp_pos _).le
    intro G hg
    obtain ⟨hS,hU⟩ := not_or.mp hg
    apply le_trans _ (hs G (lt_of_not_ge hU))
    refine measureReal_mono ?_
    intro J hj
    change (L (G ∪ J):ℝ) < (phi f a - ε)*n at hj
    change (L (G ∪ J):ℝ) < (F (i+2) G:ℝ) - ε/2*n
    have hi := (abs_le.mp (show |(F (i+2) G:ℝ) - n*f i a| ≤ ε/2*n
      from le_of_not_gt hS)).1
    linarith [mul_le_mul_of_nonneg_right (phi_le h ha i) np.le]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg),
    ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact aux.trans (add_le_add (measureReal_union_le S U) le_rfl)

universe w

/-- Conditional theorem only. The arguments are the precise outstanding constructions. -/
theorem from_two_inputs (q : Interpolation) (conn : Connector) : Theorem12.{w} :=
  from_interpolation q (joining_of_connector (fixed_of_mean q.mean) conn)

#print axioms from_two_inputs
end LongCycles
