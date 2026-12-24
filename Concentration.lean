module
public import Reduction
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Finite product integral over active coordinates. -/
def avg (p : I) (S : Finset α) (Y : Set α → ℝ) : ℝ :=
  ∫ G, Y G ∂setBer((S : Set α),p)

omit [DecidableEq α] in
theorem avg_sum (p : I) (S : Finset α) (Y : Set α → ℝ) :
    avg p S Y = ∑ T ∈ S.powerset,
      (p:ℝ)^T.card * (1-p:ℝ)^(S.card-T.card) * Y (T : Set α) := by
  classical
  rw [avg, integral_fintype Integrable.of_finite]
  let U := (Finset.univ : Finset (Set α)).filter (fun G : Set α ↦ G ⊆ (S : Set α))
  have e : U ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset e]
  · symm
    refine Finset.sum_bij (fun T _ ↦ (↑T : Set α)) ?_ ?_ ?_ ?_
    · intro T h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.coe_subset.mpr
        (Finset.mem_powerset.mp h)⟩
    · intro T _ T' _ e
      exact Finset.coe_injective e
    · intro G h
      refine ⟨G.toFinset, Finset.mem_powerset.mpr ?_, by simp⟩
      apply Finset.coe_subset.mp
      simpa using (Finset.mem_filter.mp h).2
    · intro T h
      have sub := Finset.coe_subset.mpr (Finset.mem_powerset.mp h)
      rw [setBernoulli_real_singleton p sub (Set.toFinite _),
        Set.ncard_sdiff' sub (Set.toFinite _), Set.ncard_coe_finset,
        Set.ncard_coe_finset, smul_eq_mul]
  · intro G h hg
    have bad : ¬G ⊆ (S : Set α) := fun he ↦ hg (Finset.mem_filter.mpr ⟨h,he⟩)
    simp [measureReal_def,setBernoulli_singleton_of_not_subset p bad]


def mix (p : I) (a : α) (Y : Set α → ℝ) (G : Set α) :=
  (1-p:ℝ)*Y G + (p:ℝ)*Y (insert a G)

theorem avg_insert (p : I) {S : Finset α} {a : α} (ha : a ∉ S) (Y : Set α → ℝ) :
    avg p (insert a S) Y = avg p S (mix p a Y) := by
  rw [avg_sum, avg_sum, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T ht
  have h := Finset.mem_powerset.mp ht
  have hT : a ∉ T := fun e ↦ ha (h e)
  have hs := Finset.card_le_card h
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hT, Finset.coe_insert,
    show S.card+1-T.card = S.card-T.card+1 by omega, Nat.add_sub_add_right,
    pow_succ, pow_succ]
  unfold mix
  ring

def BoundedChange (Y : Set α → ℝ) (B : ℝ) : Prop :=
  ∀ a G, |Y (insert a G) - Y G| ≤ B

omit [Fintype α] [DecidableEq α] in
theorem mix_change {Y : Set α → ℝ} {B : ℝ} (h : BoundedChange Y B) (p : I) (a : α) :
    BoundedChange (mix p a Y) B := by
  intro b G
  have e : mix p a Y (insert b G) - mix p a Y G =
      (1-p:ℝ)*(Y (insert b G)-Y G) + (p:ℝ)*(Y (insert b (insert a G))-Y (insert a G)) := by
    unfold mix
    rw [Set.insert_comm a b]
    ring
  rw [e]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr p.property.2),
    abs_of_nonneg p.property.1]
  have t := mul_le_mul_of_nonneg_left (h b G) (sub_nonneg.mpr p.property.2)
  have u := mul_le_mul_of_nonneg_left (h b (insert a G)) p.property.1
  linarith

private theorem centered_exp {d B t : ℝ} (p : I) (hd : |d| ≤ B) (ht : |t| * B ≤ 1) :
    (1-p:ℝ) * exp (-(p:ℝ)*(t*d)) + (p:ℝ) * exp ((1-p:ℝ)*(t*d)) ≤
      exp ((p:ℝ)*(t*B)^2) := by
  have hp := p.property.1
  have hq := sub_nonneg.mpr p.property.2
  have htd : |t*d| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hd (abs_nonneg t)).trans ht
  have h (x : ℝ) (hx : |x| ≤ 1) : exp x ≤ 1+x+x^2 := by
    linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le hx)).2]
  have h0 := h (-(p:ℝ)*(t*d)) (by
    rw [abs_mul, abs_neg, abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) p.property.2).trans htd)
  have h1 := h ((1-p:ℝ)*(t*d)) (by
    rw [abs_mul, abs_of_nonneg hq]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans htd)
  have hs : d^2 ≤ B^2 := by nlinarith [abs_le.mp hd, sq_abs d, abs_nonneg d]
  have sub := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg t)) hp
  apply le_trans _ (add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left h0 hq, mul_le_mul_of_nonneg_left h1 hp,
    sub, sq_nonneg ((p:ℝ)*t*d)]

theorem product_mgf (p : I) (S : Finset α) {Y : Set α → ℝ} {B t : ℝ}
    (h : BoundedChange Y B) (ht : |t| * B ≤ 1) :
    avg p S (fun G ↦ exp (t*(Y G-avg p S Y))) ≤
      exp (S.card*((p:ℝ)*(t*B)^2)) := by
  induction S using Finset.induction_on generalizing Y with
  | empty => simp [avg_sum]
  | @insert a S ha ih =>
    rw [avg_insert p ha, avg_insert p ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih (mix_change h p a)) (exp_pos _).le)
    unfold avg
    rw [← integral_mul_const]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro G
    let m := avg p S (mix p a Y)
    let z := t * (mix p a Y G - m)
    let d := Y (insert a G) - Y G
    change (1-p:ℝ)*exp (t*(Y G-m)) + (p:ℝ)*exp (t*(Y (insert a G)-m)) ≤
      exp z * exp ((p:ℝ)*(t*B)^2)
    have h0 : t*(Y G-m) = z + -(p:ℝ)*(t*d) := by unfold z d mix; ring
    have h1 : t*(Y (insert a G)-m) = z + (1-p:ℝ)*(t*d) := by unfold z d mix; ring
    rw [h0,h1,exp_add,exp_add]
    have he := mul_le_mul_of_nonneg_left (centered_exp p (h a G) ht) (exp_pos z).le
    unfold d
    linarith only [he]

