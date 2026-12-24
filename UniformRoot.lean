module
public import RootBounds
public import RootEvent
public import Mathlib.Analysis.Normed.Group.Tannery
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


theorem log_comparison {a t : ℝ} (p : 0 < a)
    (h : E j t ≤ C d*a ∧ a ≤ C d*E j t) :
    |log a - temp j*t| ≤ log (C d) := by
  have cp : 0 < C d := by linarith [C_ge d]
  have lo := log_le_log (posE ..) h.1
  have hi := log_le_log p h.2
  rw [log_mul cp.ne' p.ne',E,log_exp] at lo
  rw [log_mul cp.ne' (posE ..).ne',E,log_exp] at hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem denom_pos (K j : ℕ) (x : Fin d → ℝ) :
    0 < doubleSum K j (fun i ↦ z K j (x i)) := by
  have h (i : Fin d) : 0 ≤ z K j (x i) := (z_pos ..).le
  exact lt_of_lt_of_le (add_pos (lt_of_lt_of_le zero_lt_one (single_ge h)) (posE ..))
    (double_ge K j h)

theorem numerator_pos (K j : ℕ) (x : Fin d → ℝ) :
    0 < 2*singleSum (fun i ↦ z K j (x i)) :=
  mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (single_ge (fun _ ↦ (z_pos ..).le)))

def err (d j : ℕ) := (2*log (C d)) / temp j

theorem approx_root (hk : 2 ≤ K) (j : ℕ) (x : Fin d → ℝ) :
    |warm K j x - frozen K x| ≤ err d j := by
  have p := temp_pos j
  have a := abs_le.mp (log_comparison (numerator_pos K j x) (num_bounds K j x))
  have b := abs_le.mp (log_comparison (denom_pos K j x) (den_bounds j hk x))
  unfold warm frozen err
  dsimp only
  rw [abs_le,← neg_div,div_le_iff₀ p,le_div_iff₀ p]
  constructor <;> field_simp <;> linarith

theorem err_zero (d : ℕ) : Tendsto (err d) atTop (𝓝 0) := by
  have h : Tendsto temp atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ ↦ (j:ℝ)) (fun _ ↦ by unfold temp; linarith)
      tendsto_natCast_atTop_atTop
  exact h.const_div_atTop _

theorem warm_cont (K j d : ℕ) : Continuous (warm K j (d := d)) := by
  have cm (i : Fin d) : Continuous (fun x : Fin d → ℝ ↦ z K j (x i)) := by
    unfold z E
    fun_prop (disch := intros; positivity)
  have c : Continuous (fun x : Fin d → ℝ ↦ doubleSum K j (fun i ↦ z K j (x i))) := by
    unfold doubleSum
    apply Continuous.add
    · fun_prop
    · apply continuous_finsetSum
      intro i _
      by_cases h : i.1 = i.2 <;> simp only [cross,h,↓reduceIte] <;> fun_prop
  unfold warm
  dsimp only
  refine continuous_const.add (Continuous.div_const (Continuous.sub
    (Continuous.log ?_ (fun x ↦ (numerator_pos K j x).ne'))
    (c.log (fun x ↦ (denom_pos K j x).ne'))) _)
  unfold singleSum
  fun_prop

#print axioms approx_root
end Rec
end LongCycles
