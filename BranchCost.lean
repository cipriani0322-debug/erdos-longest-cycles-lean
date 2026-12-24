module
public import RootMax
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Rec
open scoped Classical
open Marks
variable {K j d : ℕ} {c : ℝ}


/-- Exponential at inverse temperature j+1. -/
def E (j : ℕ) (t : ℝ) := exp (temp j*t)

theorem posE (j : ℕ) (t : ℝ) : 0 < E j t := exp_pos _
theorem monoE (j : ℕ) : Monotone (E j) :=
  fun _ _ h ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (temp_pos _).le)
theorem addE (j : ℕ) (x y : ℝ) : E j (x+y) = E j x * E j y := by
  rw [E,mul_add,exp_add]; rfl
@[simp] theorem zeroE (j : ℕ) : E j 0 = 1 := by simp [E]
theorem geE {t : ℝ} (j : ℕ) (h : 0 ≤ t) : 1 ≤ E j t := (zeroE _).symm.le.trans (monoE _ h)
theorem leE {t : ℝ} (j : ℕ) (h : t ≤ 0) : E j t ≤ 1 := (monoE _ h).trans_eq (zeroE _)

/-- Normalized form of (5.3). -/
def z (K j : ℕ) (x : ℝ) := (E j (K-M K) + E j (K+x)) /
  (1+E j (-2*M K)+E j (x-M K))

theorem z_pos (K j : ℕ) (x : ℝ) : 0 < z K j x := by unfold z E; positivity

theorem z_cap (K j : ℕ) (x : ℝ) : z K j x ≤ E j (K+M K) := by
  have m : 0 ≤ M K := by unfold M; positivity
  rw [z,div_le_iff₀ (by unfold E; positivity),mul_add,mul_add,mul_one,← addE,← addE,
    show K+M K+-2*M K = (K:ℝ)-M K by ring,show K+M K+(x-M K) = (K:ℝ)+x by ring]
  linarith [posE j (K+M K)]

theorem z_compare (K j : ℕ) (x : ℝ) :
    E j (level K x) ≤ 3*(1+z K j x) ∧ z K j x ≤ 2*E j (level K x) := by
  have m : 0 ≤ M K := by unfold M; positivity
  have k : 0 ≤ (K:ℝ) := by positivity
  have bound := leE j (by linarith : -2*M K ≤ 0)
  have p := z_pos K j x
  have den : 0 < 1+E j (-2*M K)+E j (x-M K) := by unfold E; positivity
  have eq : z K j x * (1+E j (-2*M K)+E j (x-M K)) =
      E j (K-M K) + E j (K+x) := div_mul_cancel₀ _ den.ne'
  have pos := posE j (K-M K)
  by_cases h : x ≤ M K
  · rw [level,min_eq_right h]
    have a := leE j (sub_nonpos.mpr h)
    have b := leE j (show (K:ℝ)-M K ≤ 0 by unfold M; linarith)
    have lower : E j (K+x) ≤ 3*z K j x := by
      linarith [mul_le_mul_of_nonneg_left (by linarith :
        1+E j (-2*M K)+E j (x-M K) ≤ 3) p.le]
    have upper : z K j x ≤ 1+E j (K+x) := by
      have hh : 1 ≤ 1+E j (-2*M K)+E j (x-M K) := by
        linarith [posE j (-2*M K),posE j (x-M K)]
      linarith [le_mul_of_one_le_right p.le hh]
    rcases le_total 0 ((K:ℝ)+x) with hh|hh
    · rw [max_eq_right hh]
      constructor <;> linarith [geE j hh]
    · rw [max_eq_left hh,zeroE]
      constructor <;> linarith [leE j hh]
  · rw [level,min_eq_left (le_of_not_ge h),max_eq_right (by positivity)]
    have a := geE j (sub_nonneg.mpr (le_of_not_ge h))
    have dd : 1+E j (-2*M K)+E j (x-M K) ≤ 3*E j (x-M K) := by linarith
    constructor
    · apply le_of_mul_le_mul_right _ (posE j (x-M K))
      rw [← addE, show K+M K+(x-M K) = (K:ℝ)+x by ring]
      linarith [mul_le_mul_of_nonneg_left dd p.le,posE j (x-M K)]
    · linarith [z_cap K j x]

def singleSum (a : Fin d → ℝ) := 1 + ∑ i, a i

def cross (a : Fin d → ℝ) (p : Fin d × Fin d) :=
  if p.1 = p.2 then 0 else a p.1 * a p.2

def doubleSum (K j : ℕ) (a : Fin d → ℝ) :=
  1 + E j (2*(K:ℝ)-1) + 2*(∑ i, a i) + ∑ p, cross a p

def warm (K j : ℕ) (x : Fin d → ℝ) :=
  let a := fun i ↦ z K j (x i)
  K + (log (2*singleSum a) - log (doubleSum K j a))/temp j

end Rec
end LongCycles
