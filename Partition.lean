module
public import Entropy
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

/-- The baseline has already been subtracted from each matching's score. -/
structure States (i : ℕ) {n : ℕ} (G : Graph n) where
  count : ℕ
  w : Fin count → ℝ
  cap : count ≤ 2^(n+5*G.ncard)
  upper : ∀ a, w a ≤ F (i+2) G
  attained : ∃ a, w a = F (i+2) G

def States.Z {i n : ℕ} {G : Graph n} (s : States i G) (j : ℕ) :=
  ∑ a, exp (temp j * s.w a)

theorem States.Z_pos {i n : ℕ} {G : Graph n} (s : States i G) (j : ℕ) :
    0 < s.Z j := by
  obtain ⟨a,_⟩ := s.attained
  exact Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨a,Finset.mem_univ _⟩

def freeEnergy {i : ℕ} (s : ∀ {n}, (G : Graph n) → States i G) (j n : ℕ) (G : Graph n) :=
  log ((s G).Z j) / temp j

def base (i j : ℕ) := 1 + exp (-(temp j)*(2*((i:ℝ)+2)-1))

structure Ensemble (i : ℕ) where
  s : ∀ {n}, (G : Graph n) → States i G
  empty : ∀ j n, (s (∅ : Graph n)).Z j = (base i j)^n
  ratio : ∀ j n (G : Graph n) (e : Edge n),
    (s G).Z j ≤ (s (insert e G)).Z j ∧
    (s (insert e G)).Z j ≤ 10*exp (temp j*(2*((i:ℝ)+2)))*(s G).Z j

namespace Ensemble
variable {i : ℕ} (s : Ensemble i)

theorem error (c : ℝ) (hc : 1 < c) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ j, ∀ᶠ n in atTop,
      |normalized (freeEnergy s.s j n) c - meanF i n c| ≤ e j := by
  refine ⟨entropy c,entropy_zero c,?_⟩
  intro j
  filter_upwards [eventually_large c] with n hn
  apply entropy_mean _ (by linarith) hn
  intro G
  have eq := log_sum_bound (s.s G).w (temp_pos j)
    (by rw [Fintype.card_fin]; exact (s.s G).cap :
      Fintype.card (Fin (s.s G).count) ≤ 2^(n+5*G.ncard)) (s.s G).upper (s.s G).attained
  push_cast at eq
  exact eq

theorem anchor (j : ℕ) : Tendsto (fun n ↦ normalized (freeEnergy s.s j n) 0)
    atTop (𝓝 (log (base i j)/temp j)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_large 0] with n hn
  have e : density n 0 = 0 := Subtype.ext (by rw [density_val le_rfl hn,zero_div]; rfl)
  rw [normalized,bin,e,setBernoulli_zero,integral_dirac,freeEnergy,s.empty,log_pow]
  have b := temp_pos j
  field_simp

theorem edit : ∃ B : ℝ, 0 ≤ B ∧ ∀ j n, BoundedChange (freeEnergy s.s j n) B := by
  have lp := log_nonneg (by norm_num : (1:ℝ) ≤ 10)
  refine ⟨log 10 + 2*((i:ℝ)+2),by positivity,?_⟩
  intro j n e G
  obtain ⟨lo,up⟩ := s.ratio j n G e
  have l := log_le_log ((s.s G).Z_pos j) lo
  have h := log_le_log ((s.s (insert e G)).Z_pos j) up
  rw [log_mul (by positivity) ((s.s G).Z_pos j).ne',log_mul
    (by norm_num) (exp_pos _).ne',log_exp] at h
  have bp := temp_pos j
  unfold freeEnergy
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr l) bp.le),div_le_iff₀ bp]
  have jt : 1 ≤ temp j := by unfold temp; simp
  linarith [mul_le_mul_of_nonneg_left jt lp]

end Ensemble
end LongCycles
