module
public import MainResult
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

/-- In order: Uu, Uv and Uuv. The third coordinate is a joint moment. -/
abbrev Moments := ℝ × ℝ × ℝ

def box (z : Moments) : Prop :=
  z.1 ∈ Set.Icc (0:ℝ) 2 ∧ z.2.1 ∈ Set.Icc (0:ℝ) 2 ∧ z.2.2 ∈ Set.Icc (0:ℝ) 4

def factor (K j : ℕ) (z : Moments) :=
  1 + exp (temp j * (-2*((K:ℝ)+3))) +
    exp (temp j * (-3)) * (z.1 + z.2.1) + exp (temp j * (2*(K:ℝ))) * z.2.2

def value (K j : ℕ) (z : Moments) := log (max 1 (factor K j z)) / temp j

theorem value_continuous (K j : ℕ) : Continuous (value K j) := by
  unfold value
  apply Continuous.div_const
  apply Continuous.log
  · unfold factor; fun_prop
  · intro z
    exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

theorem factor_bounds (K j : ℕ) {z : Moments} (h : box z) :
    1 ≤ factor K j z ∧ factor K j z ≤ 10*exp (temp j * (2*(K:ℝ))) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := h
  have bp := temp_pos j
  have t0 : exp (temp j * (-2*((K:ℝ)+3))) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos bp.le (by linarith [Nat.cast_nonneg (α := ℝ) K]))
  have t1 : exp (temp j * (-3)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos bp.le (by norm_num))
  have t2 : 1 ≤ exp (temp j * (2*(K:ℝ))) := one_le_exp_iff.mpr (by positivity)
  unfold factor
  constructor
  · exact le_trans (le_trans (le_add_of_nonneg_right (exp_pos _).le)
      (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (add_nonneg a c))))
      (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le e))
  · linarith [mul_le_mul_of_nonneg_left f (exp_pos (temp j * (2*(K:ℝ)))).le,
      mul_le_mul_of_nonneg_right t1 (add_nonneg a c)]

def unmatched (K j : ℕ) (x : ℝ) := exp (temp j*(x-K))
def independent (K j : ℕ) (z : ℝ × ℝ) : Moments :=
  (unmatched K j z.1,unmatched K j z.2,unmatched K j z.1 * unmatched K j z.2)

theorem at_product (K j : ℕ) (z : ℝ × ℝ) :
    value K j (independent K j z) = soft K j z := by
  have e : factor K j (independent K j z) = 1 + exp (temp j * (-2*((K:ℝ)+3))) +
      exp (temp j * (z.1-((K:ℝ)+3))) + exp (temp j * (z.2-((K:ℝ)+3))) +
      exp (temp j * (z.1+z.2)) := by
    simp only [factor,independent,unmatched,mul_add,← exp_add]
    ring_nf
  unfold value
  rw [e,max_eq_right (by
    have aux (x y : ℝ) : x ≤ x + exp y := le_add_of_nonneg_right (exp_pos _).le
    exact (aux _ _).trans ((aux _ _).trans ((aux _ _).trans (aux _ _))))]
  rfl

structure Gadget (i : ℕ) where
  s : ∀ {n}, (G : Graph n) → States i G
  empty : ∀ j n, (s (∅ : Graph n)).Z j = (base i j)^n
  U : ℕ → ∀ {n}, Edge n → Graph n → Moments
  bounded : ∀ j n (e : Edge n) G, e ∉ G → box (U j e G)
  extension : ∀ j n (e : Edge n) G, e ∉ G →
    (s (insert e G)).Z j = factor (i+2) j (U j e G) * (s G).Z j

namespace Gadget
variable {i n : ℕ} (w : Gadget i)

def ensemble : Ensemble i where
  s := w.s
  empty := w.empty
  ratio := by
    intro j n G e
    have p := (w.s G).Z_pos j
    by_cases he : e ∈ G
    · rw [Set.insert_eq_of_mem he]
      refine ⟨le_rfl,le_mul_of_one_le_left p.le ?_⟩
      have b := temp_pos j
      linarith [one_le_exp_iff.mpr (by positivity : 0 ≤ temp j*(2*((i:ℝ)+2)))]
    · rw [w.extension j n e G he]
      obtain ⟨a,b⟩ := factor_bounds (i+2) j (w.bounded j n e G he)
      push_cast at b
      exact ⟨le_mul_of_one_le_left p.le a,mul_le_mul_of_nonneg_right b p.le⟩

theorem increment_eq (j : ℕ) (e : Edge n) (G : Graph n) (he : e ∉ G) :
    diffAt e (freeEnergy w.s j n) G = value (i+2) j (w.U j e G) := by
  have lb := (factor_bounds (i+2) j (w.bounded j n e G he)).1
  rw [diffAt,freeEnergy,freeEnergy,w.extension j n e G he,log_mul
    (lt_of_lt_of_le zero_lt_one lb).ne' ((w.s G).Z_pos j).ne',value,max_eq_right lb]
  ring

end Gadget
end LongCycles
