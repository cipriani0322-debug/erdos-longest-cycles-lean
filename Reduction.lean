module
public import Penalty
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

universe u

/-- Proposition 2.1 restricted to c > 1. The index i represents K = i+2. -/
def FixedLimits (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ i : ℕ, ∀ c : ℝ, 1 < c →
    Tendsto (fun n ↦ meanF i n c) atTop (𝓝 (f i c)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      (bin n c).real {G | ε*n < |(F (i+2) G : ℝ) - n * f i c|} ≤ 2 * exp (-a*n)

/-- Proposition 2.2, preserving the order of the quantifiers on i and the interval. -/
def UniformSlopes (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ l u : ℝ, 1 < l → l ≤ u → ∃ d D : ℝ, 0 < d ∧ d ≤ D ∧
    ∀ i : ℕ, ∀ a b : ℝ, l ≤ a → a ≤ b → b ≤ u →
      d * (b-a) ≤ f i b - f i a ∧ f i b - f i a ≤ D * (b-a)

def phi (f : ℕ → ℝ → ℝ) (c : ℝ) : ℝ := ⨅ i : ℕ, f i c

/-- Lemma 6.3 with a polynomial weight, for the conditioning proof of §7. -/
def Joining (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 1 < a → a < b → ∀ ε : ℝ, 0 < ε →
    Summable fun n : ℕ ↦ ((n.choose 2 : ℝ)+1) *
      (bin n b).real {G | (L G:ℝ) < (phi f a - ε)*n}

variable {f : ℕ → ℝ → ℝ}

theorem penalty_limit (h : FixedLimits f) {c : ℝ} (hc : 1 < c) :
    Tendsto (fun i ↦ f i c) atTop (𝓝 (phi f c)) := by
  apply tendsto_atTop_ciInf
  · intro i j hij
    exact le_of_tendsto_of_tendsto (h j c hc).1 (h i c hc).1
      (Eventually.of_forall fun n ↦ meanF_anti n c hij)
  · refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact ge_of_tendsto (h i c hc).1 (Eventually.of_forall fun n ↦ meanF_nonneg i n c)

theorem slopes_limit (h : FixedLimits f) (u : UniformSlopes f) : Slopes (phi f) := by
  intro l r hl hr
  obtain ⟨d,D,hd,hdD,hb⟩ := u l r hl hr
  refine ⟨d,D,hd,hdD,?_⟩
  intro a b ha hab hb'
  have A := penalty_limit h (hl.trans_le ha)
  have B := penalty_limit h ((hl.trans_le ha).trans_le hab)
  exact ⟨ge_of_tendsto (B.sub A) (Eventually.of_forall fun i ↦ (hb i a b ha hab hb').1),
    le_of_tendsto (B.sub A) (Eventually.of_forall fun i ↦ (hb i a b ha hab hb').2)⟩


theorem upper_path (h : FixedLimits f) {c ε : ℝ} (hc : 1 < c) (he : 0 < ε) :
    Summable fun n : ℕ ↦ ((n.choose 2:ℝ)+1) *
      (bin n c).real {G | (phi f c+ε)*n ≤ (P G:ℝ)} := by
  obtain ⟨i,hi⟩ := ((penalty_limit h hc).eventually_lt_const
    (show phi f c < phi f c + ε/3 by linarith)).exists
  obtain ⟨a,ha,hh⟩ := (h i c hc).2 (ε/3) (by positivity)
  apply weighted_summable ha (fun n ↦ measureReal_nonneg)
  filter_upwards [hh, eventually_large 2, eventually_large (2*((i:ℝ)+2)/(ε/3))]
    with n hn hn2 hn'
  apply le_trans _ (mul_le_mul_of_nonneg_right hn2.le (exp_pos _).le)
  apply le_trans _ hn
  refine measureReal_mono ?_
  intro G hG
  change (phi f c + ε)*n ≤ (P G:ℝ) at hG
  change ε/3*n < |(F (i+2) G:ℝ) - n*f i c|
  have h1 : (P G:ℝ) ≤ F (i+2) G + 2*((i:ℝ)+2) := by
    exact_mod_cast path_F G (show 2 ≤ i+2 by omega)
  have h2 := (div_lt_iff₀ (by positivity : 0 < ε/3)).mp hn'
  have aux := mul_lt_mul_of_pos_right hi (show (0:ℝ) < n by linarith)
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem lower_cycle (h : FixedLimits f) (s : UniformSlopes f) (j : Joining f)
    {c ε : ℝ} (hc : 1 < c) (he : 0 < ε) :
    Summable fun n : ℕ ↦ ((n.choose 2:ℝ)+1) *
      (bin n c).real {G | (L G:ℝ) ≤ (phi f c - ε)*n} := by
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp ((slopes_limit h s).cont hc)
    (ε/2) (by positivity)
  let a := c - min (δ/2) ((c-1)/2)
  have ha : 1 < a := by unfold a; linarith [min_le_right (δ/2) ((c-1)/2)]
  have hac : a < c := sub_lt_self _ (lt_min (by positivity) (by linarith))
  have da : dist a c < δ := by
    rw [Real.dist_eq, abs_lt]
    unfold a
    constructor <;> linarith [min_le_left (δ/2) ((c-1)/2)]
  have hi := hδ da
  rw [Real.dist_eq,abs_lt] at hi
  apply Summable.of_norm_bounded_eventually (j a c ha hac (ε/2) (by positivity))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_large 0] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_
  intro G hg
  exact lt_of_le_of_lt hg (mul_lt_mul_of_pos_right (by linarith) hn)

theorem supercritical_tail (h : FixedLimits f) (s : UniformSlopes f) (j : Joining f)
    {c : ℝ} (hc : 1 < c) : TailControl c (phi f c) := by
  intro ε he
  apply Summable.of_norm_bounded_eventually
    ((lower_cycle h s j hc he).add (upper_path h hc he))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_large 0] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg),
      ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro G hG
  by_contra hg
  obtain ⟨hl,hp⟩ := not_or.mp hg
  have lo := (lt_div_iff₀ hn).mpr (lt_of_not_ge hl)
  have up := (div_lt_iff₀ hn).mpr (lt_of_not_ge hp)
  have ord : (L G:ℝ)/n ≤ (P G:ℝ)/n :=
    div_le_div_of_nonneg_right (by exact_mod_cast L_le_P G) hn.le
  have bad : ε ≤ max |(L G:ℝ)/n-phi f c| |(P G:ℝ)/n-phi f c| := by
    simpa [Bad, obs, Prod.dist_eq, Real.dist_eq] using hG
  apply (not_lt.mpr bad)
  rw [max_lt_iff, abs_lt, abs_lt]
  constructor <;> constructor <;> linarith

/-- Conditional assembly. All three arguments must still be proved for the same f. -/
theorem assemble (h : FixedLimits f) (s : UniformSlopes f) (j : Joining f) :
    Theorem12.{u} :=
  reduce_to_supercritical (phi f) (slopes_limit h s) (fun _ hc ↦ supercritical_tail h s j hc)

#print axioms assemble
end LongCycles
