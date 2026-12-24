module
public import Split
public import Entropy
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

/-- The five-term response in (4.5), specialized to M=K+3. -/
def soft (K : ℕ) (j : ℕ) (z : ℝ × ℝ) :=
  let M := (K:ℝ)+3
  let β := temp j
  log (1 + exp (β*(-2*M)) + exp (β*(z.1-M)) + exp (β*(z.2-M)) +
    exp (β*(z.1+z.2))) / β

def cut (K : ℕ) (z : ℝ × ℝ) := min (max (z.1+z.2) 0) (2*((K:ℝ)+1))
theorem cut_bound (K : ℕ) (z : ℝ × ℝ) : ‖cut K z‖ ≤ 2*((K:ℝ)+1) := by
  unfold cut
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_max_right ..) (by positivity) :
    0 ≤ cut K z)]
  exact min_le_right .. 

theorem soft_bound {K : ℕ} (j : ℕ) (z : ℝ × ℝ) (h : z.1 ≤ (K:ℝ)+1 ∧ z.2 ≤ (K:ℝ)+1) :
    cut K z ≤ soft K j z ∧ soft K j z ≤ cut K z + log 5/temp j := by
  let β := temp j
  let M := (K:ℝ)+3
  let X := max (z.1+z.2) 0
  let S := 1 + exp (β*(-2*M)) + exp (β*(z.1-M)) + exp (β*(z.2-M)) + exp (β*(z.1+z.2))
  have b : 0 < β := temp_pos _
  have m : 0 ≤ M := by unfold M; positivity
  have ca : cut K z = X := min_eq_left (max_le (by linarith [h.1,h.2]) (by positivity))
  have pos : 1 ≤ exp (β*X) := one_le_exp_iff.mpr (mul_nonneg b.le (le_max_right ..))
  have t : exp (β*(z.1+z.2)) ≤ exp (β*X) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left ..) b.le)
  have aux (x : ℝ) (hx : x ≤ 0) : exp (β*x) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos b.le hx)
  have up : S ≤ 5*exp (β*X) := by
    unfold S
    linarith [aux (-2*M) (by linarith),aux (z.1-M) (by unfold M; linarith [h.1]),
      aux (z.2-M) (by unfold M; linarith [h.2])]
  have low : exp (β*X) ≤ S := by
    unfold S X
    have t1 := exp_pos (β*(-2*M))
    have t2 := exp_pos (β*(z.1-M))
    have t3 := exp_pos (β*(z.2-M))
    rcases le_total 0 (z.1+z.2) with hh|hh
    · rw [max_eq_left hh]; linarith
    · rw [max_eq_right hh,mul_zero,exp_zero]; linarith [exp_pos (β*(z.1+z.2))]
  have l := log_le_log (exp_pos _) low
  have u := log_le_log ((exp_pos _).trans_le low) up
  rw [log_exp] at l
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at u
  rw [ca]
  change X ≤ log S/β ∧ log S/β ≤ X + log 5/β
  rw [le_div_iff₀ b,div_le_iff₀ b,add_mul,div_mul_cancel₀ _ b.ne']
  constructor <;> linarith

theorem pair_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {B : ℝ} (h : ∀ᵐ x ∂μ, x ≤ B) :
    ∀ᵐ z ∂μ.prod μ, z.1 ≤ B ∧ z.2 ≤ B := by
  exact (measurePreserving_fst.quasiMeasurePreserving.ae h).and
    (measurePreserving_snd.quasiMeasurePreserving.ae h)

def heat (K j : ℕ) (μ : ProbabilityMeasure ℝ) :=
  ∫ z, soft K j z ∂(μ.prod μ : Measure (ℝ × ℝ))

def testCut (K : ℕ) := BoundedContinuousFunction.ofNormedAddCommGroup
  (cut K) (by unfold cut; fun_prop) _ (cut_bound K)

