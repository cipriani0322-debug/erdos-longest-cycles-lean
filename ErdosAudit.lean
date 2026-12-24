module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.MeasureTheory.Integral.Bochner.Set


/-!
Independent checks for Bai and Wu, On Erdős's conjecture on longest cycles in random graphs.
The deterministic hypotheses of §5.3 are visible in Tails. No random graph limit is assumed
to have been proved by this file.
-/
noncomputable section
@[expose] public section
namespace ErdosAudit
open Real

/-- Equation (5.5) with a single successor, including the preliminary support step. -/
theorem oneChild {k a : ℝ} (hk : 2 ≤ k) :
    let v := k + max 0 (k + a) - max (2*k - 1) (k + a)
    (-k ≤ v ∧ v ≤ k) ∧ (a < -k → v = 1-k) ∧ (-k ≤ a → v = min k (1+a)) := by
  dsimp
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> constructor <;> intros <;> linarith

/-- Equation (5.5) with at least two successors. Equal largest values are allowed. -/
theorem twoChildren {k a b : ℝ} (hk : 2 ≤ k) (hba : b ≤ a) (ha : a ≤ k) :
    let v := k + max 0 (k + a) - max (max (2*k - 1) (k + a)) (2*k + a + b)
    (-k ≤ v ∧ v ≤ k) ∧ (a < -k → v = 1-k) ∧
      (-k ≤ a → v = min (min k (1+a)) (-b)) := by
  dsimp
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> constructor <;> intros <;> linarith

/-- The zero-temperature maximum for the increment (4.5). -/
theorem increment {M K x y : ℝ} (hm : K < M) (hk : 2 ≤ K) (hx : x ≤ K) (hy : y ≤ K) :
    max (max (max (max 0 (-2*M)) (x-M)) (y-M)) (x+y) = max 0 (x+y) := by
  rw [max_eq_left (show -2*M ≤ 0 by linarith), max_eq_left (show x-M ≤ 0 by linarith),
      max_eq_left (show y-M ≤ 0 by linarith)]

/-- Poisson probability of at most one point. -/
def q (s : ℝ) : ℝ := (1+s) * exp (-s)

private theorem dq (x : ℝ) : HasDerivAt q (-x * exp (-x)) x := by
  unfold q
  convert ((hasDerivAt_id' x).const_add 1).mul (hasDerivAt_id' x).neg.exp using 1
  simp only [Pi.neg_apply]
  ring


private theorem rising (f g : ℝ → ℝ) (d : ∀ x, HasDerivAt f (g x) x)
    {a b : ℝ} (hab : a ≤ b) (h : ∀ x, a < x → x < b → 0 ≤ g x) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (d x).continuousAt
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f g hlt hc.continuousOn
    (fun x _ ↦ d x)
  have hh := h x hx.1 hx.2
  rw [e, le_div_iff₀ (sub_pos.mpr hlt)] at hh
  linarith

private theorem expLogNeg {c : ℝ} (hc : 0 < c) : exp (-log c) = 1/c := by
  rw [exp_neg, exp_log hc, one_div]

/-- Lower bound for q(s) - q(log c) by integrating its derivative. -/
private theorem qLower {c s : ℝ} (hc : 1 < c) (hs : 0 ≤ s) (h : s ≤ log c) :
    log c * (log c - s) / (2*c) ≤ q s - q (log c) := by
  have cp : 0 < c := by linarith
  have d (x : ℝ) : HasDerivAt (fun t ↦ -q t - t^2/(2*c))
      (x * (exp (-x) - 1/c)) x := by
    convert (dq x).neg.sub (((hasDerivAt_id' x).pow 2).div_const (2*c)) using 1
    ring
  have hq := rising _ _ d h (by
    intro x hx hxl
    apply mul_nonneg (by linarith)
    rw [← expLogNeg cp]
    exact sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))
  have hsq : 0 ≤ s * (log c - s) / (2*c) :=
    div_nonneg (mul_nonneg hs (sub_nonneg.mpr h)) (by positivity)
  field_simp at hq hsq ⊢
  linarith

/-- The quadratic upper bound on Q_c at its stationary point. -/
private theorem QUpper {c r : ℝ} (hc : 1 < c) (hr : log c ≤ r) :
    exp (-r) + r/c - q (log c) ≤ (r - log c)^2/2 := by
  have cp : 0 < c := by linarith
  have d (x : ℝ) : HasDerivAt (fun t ↦ (t-log c)^2/2 - exp (-t) - t/c)
      (x-log c + exp (-x) - 1/c) x := by
    convert (((((hasDerivAt_id' x).sub_const (log c)).pow 2).div_const 2).sub
      (hasDerivAt_id' x).neg.exp).sub ((hasDerivAt_id' x).div_const c) using 1
    simp only [Pi.neg_apply]
    ring
  have hq := rising _ _ d hr (by
    intro x hx _
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (log c - x))
      (exp_pos (-log c)).le
    rw [← exp_add, show log c - x + -log c = -x by ring] at he
    rw [← expLogNeg cp]
    nlinarith [exp_le_one_iff.mpr (show -log c ≤ 0 by linarith [log_pos hc])])
  unfold q
  rw [expLogNeg cp] at hq ⊢
  field_simp at hq ⊢
  linarith


/-- The exact deterministic data used after Poisson splitting.
Only indices 1 through K-1 are used for r. -/
structure Tails (K : ℕ) (c : ℝ) (s r : ℕ → ℝ) : Prop where
  big : 2 ≤ K
  supcrit : 1 < c
  spos : 0 < s 1
  nonneg : ∀ j, 0 ≤ s j
  sm : Antitone s
  rm : ∀ i j, 1 ≤ i → i ≤ j → r i ≤ r j
  cross : s 0 ≤ r 1
  bound : ∀ j, 1 ≤ j → j < K → r j ≤ c
  posRec : ∀ j, 1 ≤ j → j < K → s j = s (j-1) * exp (log c - r j)
  negRec : ∀ j, 1 ≤ j → j+1 < K → r j / c = q (s j) - exp (-r (j+1))
  last : r (K-1) / c = q (s (K-1))

namespace Tails
variable {K : ℕ} {c : ℝ} {s r : ℕ → ℝ} (t : Tails K c s r)
include t

/-- The first factor of (5.7) cannot exceed one. -/
theorem base : log c ≤ r 1 := by
  have h := t.sm (show 0 ≤ 1 by decide)
  have e := t.posRec 1 le_rfl (by have := t.big; omega)
  simp only [Nat.sub_self] at e
  by_contra! hbad
  have he : 1 < exp (log c - r 1) := by
    rw [← exp_zero, exp_lt_exp]
    linarith
  nlinarith [t.spos]

/-- Equation (5.10), including the terminal index. -/
theorem quadratic {j : ℕ} (hj : 1 ≤ j) (hjK : j < K) :
    max (log c - s j) 0 ≤ c / log c * (r j - log c)^2 := by
  have cp : 0 < c := by linarith [t.supcrit]
  have lp := log_pos t.supcrit
  have aux : q (s j) ≤ exp (-r j) + r j/c := by
    by_cases h : j+1 < K
    · have e := t.negRec j hj h
      have hle := exp_le_exp.mpr (neg_le_neg (t.rm j (j+1) hj (by omega)))
      linarith
    · have e := t.last
      rw [show K-1 = j by omega] at e
      linarith [exp_pos (-r j)]
  have hn : 0 ≤ c / log c * (r j - log c)^2 := by positivity
  apply max_le _ hn
  rcases le_total (s j) (log c) with h | h
  · have hq := qLower t.supcrit (t.nonneg j) h
    have he := QUpper t.supcrit (t.base.trans (t.rm _ _ le_rfl hj))
    have hz : log c * (log c - s j) / (2*c) ≤ (r j - log c)^2/2 := by linarith
    field_simp at hz ⊢
    nlinarith
  · linarith

/-- Equality propagates up to the last threshold, contradicting (5.9), even at K=2. -/
theorem strict : log c < r 1 := by
  have cp : 0 < c := by linarith [t.supcrit]
  have hK := t.big
  apply lt_of_le_of_ne t.base
  intro eq
  have force (j : ℕ) (hj : 1 ≤ j) (hk : j < K) (e : r j = log c) : s j = log c := by
    have h := t.quadratic hj hk
    simp only [e, sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_zero, max_le_iff] at h
    linarith [h.1, t.cross, t.sm (Nat.zero_le j)]
  have all (j : ℕ) (hj : 1 ≤ j) (hk : j < K) : r j = log c := by
    induction j, hj using Nat.le_induction with
    | base => exact eq.symm
    | succ i hi ih =>
      have ei := ih (by omega)
      have h := t.negRec i hi hk
      rw [force i hi (by omega) ei, ei, q, expLogNeg cp] at h
      apply neg_injective
      apply exp_injective
      rw [expLogNeg cp]
      field_simp at h ⊢
      linarith
  have e := all (K-1) (by omega) (by omega)
  have h := t.last
  rw [force (K-1) (by omega) (by omega) e, e, q, expLogNeg cp] at h
  field_simp at h
  linarith


/-- One propagation step in the proof of (5.11). -/
theorem step {u : ℝ} (hu : c ≤ u) {j : ℕ} (hj : 1 ≤ j) (hk : j+1 < K) :
    r (j+1) - log c ≤ exp u * ((r 1 - log c) + (r j - log c)) := by
  have cp : 0 < c := by linarith [t.supcrit]
  have lp := log_pos t.supcrit
  have le1 := t.base.trans (t.rm 1 j le_rfl hj)
  have le2 := t.base.trans (t.rm 1 (j+1) le_rfl (by omega))
  have qs : q (log c) - q (s j) ≤ r 1 - log c := by
    rcases le_total (s j) (log c) with h | h
    · have hh := qLower t.supcrit (t.nonneg j) h
      have hz : 0 ≤ log c * (log c - s j) / (2*c) :=
        div_nonneg (mul_nonneg lp.le (sub_nonneg.mpr h)) (by positivity)
      linarith [t.base]
    · have d (x : ℝ) : HasDerivAt (fun v ↦ q v + v) (-x * exp (-x) + 1) x :=
        (dq x).add (hasDerivAt_id' x)
      have b := rising _ _ d h (by
        intro x _ _
        rw [exp_neg, ← div_eq_mul_inv]
        have := (div_le_iff₀ (exp_pos x)).mpr (show x ≤ 1 * exp x by
          linarith [add_one_le_exp x])
        rw [neg_div]
        linarith)
      linarith [t.sm (Nat.zero_le j), t.cross]
  have eq : exp (-log c) - exp (-r (j+1)) =
      q (log c) - q (s j) + (r j - log c)/c := by
    have hn := t.negRec j hj hk
    unfold q at *
    rw [expLogNeg cp]
    field_simp at hn ⊢
    linarith
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp (r (j+1) - log c))
    (exp_pos (-r (j+1))).le
  rw [← exp_add, show r (j+1) - log c + -r (j+1) = -log c by ring] at e
  have low := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg ((t.bound (j+1) (by omega) hk).trans hu)))
    (sub_nonneg.mpr le2)
  have hd : (r j - log c)/c ≤ r j - log c :=
    div_le_self (by linarith) t.supcrit.le
  rw [exp_neg, ← div_eq_mul_inv] at low
  rw [mul_comm (exp u), ← div_le_iff₀ (exp_pos u)]
  linarith

/-- Iterating the positive recursion. -/
theorem decay (j : ℕ) (h : j < K) :
    s j ≤ r 1 * exp (-(j:ℝ) * (r 1 - log c)) := by
  induction j with
  | zero => simpa using t.cross
  | succ i ih =>
    rw [t.posRec _ (by omega) h, Nat.add_sub_cancel, Nat.cast_succ,
        show -((i:ℝ)+1) * (r 1 - log c) =
          -(i:ℝ)*(r 1 - log c) + (log c-r 1) by ring, exp_add, ← mul_assoc]
    exact mul_le_mul (ih (by omega))
      (exp_le_exp.mpr (sub_le_sub_left (t.rm 1 (i+1) le_rfl (by omega)) _))
      (exp_pos _).le ((t.nonneg i).trans (ih (by omega)))

end Tails


/-- Iteration constants depending only on the upper endpoint and the number of steps. -/
private def coeff (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => exp u * (1 + coeff u j)

private theorem coeffPos (u : ℝ) (j : ℕ) : 0 < coeff u j := by
  induction j with
  | zero => simp [coeff]
  | succ i ih => rw [coeff]; positivity

/-- Equations (5.11) and (5.12) combined. The witness is chosen before K, c and the tails. -/
theorem uniformGap {l u : ℝ} (hl : 1 < l) (hu : l ≤ u) {J : ℕ}
    (hJ : 1 ≤ J) (hjl : 1 < J * log l) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (K : ℕ) (c : ℝ) (s r : ℕ → ℝ), J < K → l ≤ c → c ≤ u →
      Tails K c s r → κ ≤ r 1 - log c := by
  have lp := log_pos hl
  have upl : 0 < u := by linarith
  let B := coeff u (J-1)
  have bp : 0 < B := coeffPos _ _
  let C := u / log l * B^2
  have cp : 0 < C := by unfold C; positivity
  refine ⟨(J * log l - 1) / ((1 + J*u) * C), by positivity, ?_⟩
  intro K c s r hk lc cu t
  have hp := log_pos t.supcrit
  have hlc := log_le_log (show 0 < l by linarith) lc
  let δ := r 1 - log c
  have dp : 0 < δ := sub_pos.mpr t.strict
  have du : δ ≤ u := by unfold δ; linarith [t.bound 1 le_rfl (by omega)]
  have iter (i : ℕ) (hi : i+1 < K) : r (i+1) - log c ≤ coeff u i * δ := by
    induction i with
    | zero => simp [coeff, δ]
    | succ i ih =>
      apply (t.step cu (show 1 ≤ i+1 by omega) hi).trans
      rw [coeff, mul_assoc, add_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (ih (by omega))) (exp_pos _).le
  have upper : log c - s J ≤ C * δ^2 := by
    have e := iter (J-1) (by omega)
    rw [Nat.sub_add_cancel hJ] at e
    apply (le_max_left _ 0).trans
    apply (t.quadratic hJ hk).trans
    unfold C
    rw [mul_assoc, ← mul_pow]
    have hr := sub_nonneg.mpr (t.base.trans (t.rm 1 J le_rfl hJ))
    have hdiv : c / log c ≤ u / log l := by gcongr
    exact mul_le_mul hdiv (pow_le_pow_left₀ hr e 2) (sq_nonneg _) (by positivity)
  have lower : (1 + J*δ) * s J ≤ log c + δ := by
    have e := t.decay J hk
    change s J ≤ r 1 * exp (-(J:ℝ) * δ) at e
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at e
    have a := mul_le_mul_of_nonneg_left (add_one_le_exp (J*δ)) (t.nonneg J)
    have b : log c + δ = r 1 := by unfold δ; ring
    linarith
  have cmp : (J * log l - 1) * δ ≤ ((1 + J*u) * C) * δ^2 := by
    calc
      _ ≤ (J * log c - 1) * δ := by gcongr
      _ ≤ (1 + J*δ) * (log c - s J) := by linarith
      _ ≤ (1 + J*u) * (C * δ^2) := by
        apply le_trans (mul_le_mul_of_nonneg_left upper (by positivity))
        gcongr
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ dp
  linarith

/-- The summable geometric envelope in Lemma 5.3, including the finitely many small K. -/
theorem uniformSum {l u : ℝ} (hl : 1 < l) (hu : l ≤ u) :
    ∃ A : ℝ, ∀ (K : ℕ) (c : ℝ) (s r : ℕ → ℝ), l ≤ c → c ≤ u → Tails K c s r →
      (∑ j ∈ Finset.range K, s j / c) ≤ A := by
  have lp := log_pos hl
  obtain ⟨J, hj⟩ := exists_nat_gt (1 / log l)
  have hjl := (div_lt_iff₀ lp).mp hj
  have hjp : 0 < (J:ℝ) := lt_trans (by positivity) hj
  have hjn : 1 ≤ J := by exact_mod_cast (show 0 < J by exact_mod_cast hjp)
  obtain ⟨κ, kp, gap⟩ := uniformGap hl hu hjn hjl
  have k1 : exp (-κ) < 1 := exp_lt_one_iff.mpr (by linarith)
  refine ⟨max J (1 / (1-exp (-κ))), ?_⟩
  intro K c s r lc cu t
  have cp : 0 < c := by linarith [t.supcrit]
  have rc := t.bound 1 le_rfl t.big
  by_cases hk : J < K
  · apply le_trans _ (le_max_right _ _)
    apply le_trans (b := ∑ j ∈ Finset.range K, exp (-κ)^j)
    · apply Finset.sum_le_sum
      intro j h
      rw [div_le_iff₀ cp, ← exp_nat_mul, mul_comm _ c]
      apply (t.decay j (Finset.mem_range.mp h)).trans
      apply mul_le_mul rc _ (exp_pos _).le cp.le
      apply exp_le_exp.mpr
      rw [neg_mul, mul_neg]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (gap K c s r hk lc cu t) (by positivity))
    · rw [geom_sum_eq k1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (sub_le_self _ (pow_pos (exp_pos (-κ)) K).le)
        (sub_nonneg.mpr k1.le)
  · apply le_trans _ (le_max_left _ _)
    calc
      _ ≤ ∑ _j ∈ Finset.range K, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact (div_le_one cp).mpr ((t.sm (Nat.zero_le i)).trans (t.cross.trans rc))
      _ = (K:ℝ) := by simp
      _ ≤ J := by exact_mod_cast le_of_not_gt hk


/-- The last three applications of (5.6). Here p x denotes the upper tail at x. -/
theorem threeSteps {K : ℕ} {c θ : ℝ} {s r : ℕ → ℝ} (t : Tails K c s r)
    (p : ℝ → ℝ) (hθ : 0 < θ) (h2 : θ < 1/2)
    (h : ∀ x : ℝ, x ≤ K → c * exp (-c) * p (x - 1) ≤ p x)
    (hr : r 1 = c * p (-1 - θ)) :
    3/2 < 2 - θ ∧ (c * exp (-c))^3 * (log c / c) ≤ p (2 - θ) := by
  have cp : 0 < c := by linarith [t.supcrit]
  have hk : (2:ℝ) ≤ K := by exact_mod_cast t.big
  have h0 : log c / c ≤ p (-1 - θ) := by
    rw [div_le_iff₀ cp, mul_comm, ← hr]
    exact t.base
  have h1 := h (0 - θ) (by linarith)
  have h2' := h (1 - θ) (by linarith)
  have h3 := h (2 - θ) (by linarith)
  rw [show 0 - θ - 1 = -1 - θ by ring] at h1
  rw [show 1 - θ - 1 = 0 - θ by ring] at h2'
  rw [show 2 - θ - 1 = 1 - θ by ring] at h3
  have mp := mul_nonneg cp.le (exp_pos (-c)).le
  have a := (mul_le_mul_of_nonneg_left h0 mp).trans h1
  have b := (mul_le_mul_of_nonneg_left a mp).trans h2'
  exact ⟨by linarith, by linarith [(mul_le_mul_of_nonneg_left b mp).trans h3]⟩

/-- Only zero can solve the critical survival equation of §7. -/
theorem critical {x : ℝ} (h : 1 - x = exp (-x)) : x = 0 := by
  by_contra he
  have hp := Real.add_one_lt_exp (neg_ne_zero.mpr he)
  linarith

#print axioms oneChild
#print axioms twoChildren
#print axioms increment
#print axioms Tails.base
#print axioms Tails.quadratic
#print axioms Tails.strict
#print axioms Tails.step
#print axioms Tails.decay
#print axioms uniformGap
#print axioms uniformSum
#print axioms threeSteps
#print axioms critical



open MeasureTheory

/-- Unscaled tail of a probability law. -/
def tail (μ : Measure ℝ) (x : ℝ) := μ.real (Set.Ici x)

/-- Deterministic input after splitting Poisson counts at non-atomic thresholds. -/
def SplitLaw (μ : Measure ℝ) (K : ℕ) (c θ : ℝ) : Prop :=
  let s := fun j : ℕ ↦ c * tail μ (j + θ)
  let r := fun j : ℕ ↦ c * tail μ (-(j:ℝ) - θ)
  (∀ᵐ x ∂μ, -(K:ℝ) ≤ x ∧ x ≤ K) ∧
  (∀ z : ℝ, z ≤ K → c * exp (-c) * tail μ (z - 1) ≤ tail μ z) ∧
  (∀ j, 1 ≤ j → j < K → s j = s (j-1) * exp (log c - r j)) ∧
  (∀ j, 1 ≤ j → j+1 < K → r j/c = q (s j) - exp (-r (j+1))) ∧
  r (K-1)/c = q (s (K-1))

private theorem envelope (θ : ℝ) (ht : 0 < θ) (x : ℝ) (n : ℕ) (h : x ≤ n + θ) :
    max x 0 ≤ θ + ∑ j ∈ Finset.range n, (Set.Ici (j+θ)).indicator (1 : ℝ → ℝ) x := by
  induction n with
  | zero => simpa using max_le (by simpa using h : x ≤ θ) ht.le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hn : x ≤ n + θ
    · have hn' : 0 ≤ (Set.Ici (n+θ)).indicator (1 : ℝ → ℝ) x :=
        Set.indicator_nonneg (fun _ _ ↦ by simp) x
      linarith [ih hn]
    · have e : (∑ j ∈ Finset.range n, (Set.Ici (j+θ)).indicator (1 : ℝ → ℝ) x) =
          ∑ _j ∈ Finset.range n, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have he : (j:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hj
        exact Set.indicator_of_mem (Set.mem_Ici.mpr (by linarith)) _
      rw [e, Set.indicator_of_mem (Set.mem_Ici.mpr (le_of_not_ge hn))]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Pi.one_apply]
      rw [Nat.cast_succ] at h
      exact max_le (by linarith) (by positivity)

private theorem meanBound (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : ℕ) (θ : ℝ)
    (ht : 0 < θ) (supp : ∀ᵐ x ∂μ, -(K:ℝ) ≤ x ∧ x ≤ K) :
    Integrable (fun x : ℝ ↦ max x 0) μ ∧
    (∫ x, max x 0 ∂μ) ≤ θ + ∑ j ∈ Finset.range K, tail μ (j+θ) := by
  have int : Integrable (fun x : ℝ ↦ max x 0) μ := by
    apply (integrable_const (K:ℝ)).mono' (by fun_prop)
    apply supp.mono
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le hx.2 (by positivity)
  refine ⟨int, ?_⟩
  let f := fun j : ℕ ↦ (Set.Ici (j+θ)).indicator (1 : ℝ → ℝ)
  have fi (j : ℕ) (_ : j ∈ Finset.range K) : Integrable (f j) μ :=
    (integrable_const (1:ℝ)).indicator measurableSet_Ici
  have gi := integrable_finsetSum (Finset.range K) fi
  calc
    _ ≤ ∫ x, θ + ∑ j ∈ Finset.range K, f j x ∂μ := by
      apply integral_mono_ae int ((integrable_const θ).add gi)
      exact supp.mono fun x hx ↦ envelope θ ht x K (by linarith [hx.2])
    _ = _ := by
      rw [integral_add (integrable_const θ) gi, integral_finsetSum _ fi,
          integral_const, probReal_univ, one_smul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one measurableSet_Ici


/-- Both conclusions of Lemma 5.3 for any probability law satisfying (5.6)-(5.9).
Poisson splitting and passage from (5.2) to these identities are outside this theorem. -/
theorem boundsAfterSplitting {l u : ℝ} (hl : 1 < l) (hu : l ≤ u) :
    ∃ A a : ℝ, 0 < a ∧ ∀ (K : ℕ) (c θ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      2 ≤ K → l ≤ c → c ≤ u → 0 < θ → θ < 1/2 → SplitLaw μ K c θ →
      Integrable (fun x : ℝ ↦ max x 0) μ ∧ (∫ x, max x 0 ∂μ) ≤ A ∧
        a ≤ μ.real (Set.Ioi (3/2)) := by
  obtain ⟨A, sumBound⟩ := uniformSum hl hu
  have lp : 0 < l := by linarith
  have up : 0 < u := by linarith
  have logp := log_pos hl
  refine ⟨1/2+A, (l * exp (-u))^3 * (log l / u), by positivity, ?_⟩
  intro K c θ μ inst hk lc cu ht ht' law
  obtain ⟨supp, one, sr, rr, terminal⟩ := law
  have cp : 0 < c := by linarith
  have hp : 1 < c := by linarith
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have pos (n : ℕ) (z : ℝ) (hz : z ≤ K) (hn : z ≤ (n:ℝ) - K) : 0 < tail μ z := by
    induction n generalizing z with
    | zero =>
      have e : Set.Ici z =ᵐ[μ] Set.univ := by
        apply supp.mono
        intro x hx
        apply propext
        simp only [Set.mem_Ici, Set.mem_univ, iff_true]
        rw [Nat.cast_zero] at hn
        linarith [hx.1]
      rw [tail, measureReal_congr e, probReal_univ]
      norm_num
    | succ n ih =>
      rw [Nat.cast_succ] at hn
      exact lt_of_lt_of_le (mul_pos (by positivity)
        (ih (z-1) (by linarith) (by linarith))) (one z hz)
  let s := fun j : ℕ ↦ c * tail μ (j+θ)
  let r := fun j : ℕ ↦ c * tail μ (-(j:ℝ)-θ)
  have anti : Antitone (tail μ) :=
    fun _ _ h ↦ measureReal_mono (Set.Ici_subset_Ici.mpr h)
  have t : Tails K c s r := by
    refine ⟨hk,hp,?_,?_,?_,?_,?_,?_,sr,rr,terminal⟩
    · apply mul_pos cp
      apply pos (2*K) _ (by norm_num; linarith)
      push_cast
      linarith
    · exact fun _ ↦ mul_nonneg cp.le measureReal_nonneg
    · intro i j ij
      exact mul_le_mul_of_nonneg_left (anti (by gcongr)) cp.le
    · intro i j _ ij
      have : (i:ℝ) ≤ j := by exact_mod_cast ij
      exact mul_le_mul_of_nonneg_left (anti (by linarith)) cp.le
    · apply mul_le_mul_of_nonneg_left _ cp.le
      apply anti
      norm_num
      linarith
    · intro j _ _
      have h : tail μ (-(j:ℝ)-θ) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      exact mul_le_of_le_one_right cp.le h
  obtain ⟨im, hm⟩ := meanBound μ K θ ht supp
  refine ⟨im, ?_, ?_⟩
  · have sum := sumBound K c s r lc cu t
    simp only [s, mul_div_cancel_left₀ _ cp.ne'] at sum
    linarith
  · obtain ⟨hthr, bound⟩ := threeSteps t (tail μ) ht ht' one (by simp [r])
    apply le_trans _ (measureReal_mono (Set.Ici_subset_Ioi.mpr hthr))
    apply le_trans _ bound
    have lelog := log_le_log lp lc
    have ee := exp_le_exp.mpr (neg_le_neg cu)
    gcongr
    exact (log_pos hp).le

#print axioms boundsAfterSplitting
end ErdosAudit
