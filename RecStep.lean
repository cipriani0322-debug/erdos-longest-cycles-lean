module
public import Influence
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


structure Param where
  K : ℕ
  j : ℕ

namespace Param
variable (p : Param)
def A := 1 + E p.j (-2*M p.K)
def B := E p.j (-3)
def D := E p.j (2*(p.K:ℝ))
def R := E p.j (2*(p.K:ℝ)-1)
def send (x : ℝ) := (p.B + p.D*x)/(p.A+p.B*x)
def update (a : Fin d → ℝ) :=
  2*singleSum (p.send ∘ a) / doubleSum p.K p.j (p.send ∘ a)
def rate := p.D*2/(p.B+p.D*2)

theorem Ap : 1 < p.A := lt_add_of_pos_right _ (posE ..)
theorem Bp : 0 < p.B := posE ..
theorem Dp : 0 < p.D := posE ..
theorem Rp : 0 < p.R := posE ..
theorem Ad : 0 < p.A := zero_lt_one.trans p.Ap

theorem denP {x : ℝ} (hx : 0 ≤ x) : 0 < p.A + p.B*x :=
  add_pos_of_pos_of_nonneg p.Ad (mul_nonneg p.Bp.le hx)
theorem sendP {x : ℝ} (hx : 0 ≤ x) : 0 < p.send x :=
  div_pos (add_pos_of_pos_of_nonneg p.Bp (mul_nonneg p.Dp.le hx)) (p.denP hx)

theorem rate_ok : 0 ≤ p.rate ∧ p.rate < 1 := by
  have a := p.Bp
  have b := p.Dp
  exact ⟨by unfold rate; positivity,(div_lt_one (by positivity : 0 < p.B+p.D*2)).mpr
    (by linarith)⟩

theorem send_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : p.send x ≤ p.send y := by
  apply (div_le_div_iff₀ (p.denP hx) (p.denP (hx.trans h))).mpr
  have b : p.B ≤ 1 := leE _ (by norm_num)
  have a : 1 ≤ p.D := geE _ (by positivity)
  have pos : 0 ≤ p.D*p.A-p.B*p.B := by
    nlinarith [p.Bp,p.Ap]
  linarith only [mul_nonneg pos (sub_nonneg.mpr h)]

theorem send_contract {x y r : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 2) (hy : y ∈ Set.Icc (0:ℝ) 2)
    (hr : 0 ≤ r) (h : x ≤ (1+r)*y) :
    p.send x ≤ (1+p.rate*r)*p.send y := by
  have nn := p.rate_ok.1
  rcases le_total x y with hxy|hyx
  · exact (p.send_mono hx.1 hxy).trans (le_mul_of_one_le_left (p.sendP hy.1).le
      (le_add_of_nonneg_right (mul_nonneg nn hr)))
  have a : p.D*y ≤ p.rate*(p.B+p.D*y) := by
    have bp := p.Bp
    have dp := p.Dp
    unfold rate
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hy.2 (mul_nonneg bp.le dp.le)]
  unfold send
  rw [← mul_div_assoc]
  apply div_le_div₀ _ _ (p.denP hy.1) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hyx p.Bp.le))
  · exact mul_nonneg (by positivity) (add_nonneg p.Bp.le (mul_nonneg p.Dp.le hy.1))
  · linarith only [mul_le_mul_of_nonneg_left a hr, mul_le_mul_of_nonneg_left h p.Dp.le]

theorem send_unmatched (x : ℝ) : p.send (unmatched p.K p.j x) = z p.K p.j x := by
  change (p.B + p.D*E p.j (x-p.K))/(p.A+p.B*E p.j (x-p.K)) = _
  unfold z A B D M
  rw [← addE,← addE]
  congr 2 <;> congr 1 <;> ring

theorem update_range (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) :
    p.update a ∈ Set.Ioc (0:ℝ) 2 := by
  have h (i) : 0 ≤ (p.send ∘ a) i := (p.sendP (ha i)).le
  have sp := lt_of_lt_of_le zero_lt_one (single_ge h)
  have sd := double_ge p.K p.j h
  have dp := (add_pos sp (posE ..)).trans_le sd
  exact ⟨div_pos (by positivity) dp, (div_le_iff₀ dp).mpr
    (by linarith [posE p.j (2*(p.K:ℝ)-1)])⟩

theorem update_log (x : Fin d → ℝ) :
    unmatched p.K p.j (warm p.K p.j x) = p.update (unmatched p.K p.j ∘ x) := by
  have e : p.send ∘ (unmatched p.K p.j ∘ x) = fun i ↦ z p.K p.j (x i) :=
    funext fun i ↦ p.send_unmatched (x i)
  rw [update,e]
  unfold unmatched warm
  dsimp only
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (temp_pos _).ne',
    exp_sub,exp_log (numerator_pos ..),exp_log (denom_pos ..)]


theorem update_cmp {a b : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ i, p.send (a i) ≤ r*p.send (b i)) (g : ∀ i, p.send (b i) ≤ r*p.send (a i)) :
    p.update a ≤ r*p.update b := by
  have na (i) : 0 ≤ (p.send ∘ a) i := (p.sendP (ha i)).le
  have nb (i) : 0 ≤ (p.send ∘ b) i := (p.sendP (hb i)).le
  have da := (add_pos (zero_lt_one.trans_le (single_ge na)) (posE ..)).trans_le
    (double_ge p.K p.j na)
  have db := (add_pos (zero_lt_one.trans_le (single_ge nb)) (posE ..)).trans_le
    (double_ge p.K p.j nb)
  rw [update,update,← mul_div_assoc,div_le_div_iff₀ da db]
  have e := ratio_poly na nb hr g h p.Rp.le
  unfold doubleSum singleSum
  unfold R S P2 at e
  linarith only [e]

theorem contract {a b : Fin d → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 2)
    (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 2) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, a i ≤ (1+r)*b i) (g : ∀ i, b i ≤ (1+r)*a i) :
    p.update a ≤ (1+p.rate*r)*p.update b :=
  p.update_cmp (fun i ↦ (ha i).1) (fun i ↦ (hb i).1)
    (le_add_of_nonneg_right (mul_nonneg p.rate_ok.1 hr))
    (fun i ↦ p.send_contract (ha i) (hb i) hr (h i))
    (fun i ↦ p.send_contract (hb i) (ha i) hr (g i))

end Param
end Rec
end LongCycles
