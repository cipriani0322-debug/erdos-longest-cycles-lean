module
public import TestLower
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


variable {i : ℕ}
theorem test_add (i j : ℕ) (hn : 2 ≤ n) (c : ℝ) (f : Moments → ℝ) (b : ℝ) :
    (gadget i).test j n c (fun z ↦ f z + b) = (gadget i).test j n c f + b := by
  have h (e : Edge n) (S : Finset (Edge n)) :
      avg (density n c) S (fun G ↦ f ((gadget i).U j e G)+b) =
      avg (density n c) S (fun G ↦ f ((gadget i).U j e G))+b := by
    rw [avg,avg,integral_add Integrable.of_finite (integrable_const _)]
    simp
  unfold Gadget.test
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,cardE]
  have np : (n.choose 2:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  rw [add_div,mul_div_cancel_left₀ _ np]

theorem test_neg (i j n : ℕ) (c : ℝ) (f : Moments → ℝ) :
    (gadget i).test j n c (fun z ↦ -f z) = -(gadget i).test j n c f := by
  simp [Gadget.test,avg,integral_neg,Finset.sum_neg_distrib,neg_div]

theorem test_congr (i j n : ℕ) (c : ℝ) {f g : Moments → ℝ}
    (h : ∀ z, box z → f z = g z) :
    (gadget i).test j n c f = (gadget i).test j n c g := by
  unfold Gadget.test
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  exact funext fun G ↦ h _ (box_moments i j e G)
end Local
end LongCycles
