module
public import Exposure
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


theorem desc_limit (k d : ℕ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n-k).descFactorial d:ℝ)*(c/n)^d) atTop (𝓝 (c^d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : Tendsto (fun n : ℕ ↦ 1-((k:ℝ)+d)/n) atTop (𝓝 1) := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
        ((k:ℝ)+d) |>.const_sub 1
    rw [pow_succ]
    have g := ih.mul (h.mul_const c)
    rw [one_mul] at g
    apply g.congr'
    filter_upwards [eventually_ge_atTop (k+d+1)] with n hn
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega : d ≤ n-k),
      Nat.cast_sub (by omega : k ≤ n),pow_succ]
    have nn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring

def rateSeq (c : ℝ) (k d n : ℕ) := rateN (density n c) n k d
theorem rateSeq_nn (c : ℝ) (k d n : ℕ) : 0 ≤ rateSeq c k d n := by
  have a := (density n c).property.1
  have b := sub_nonneg.mpr (density n c).property.2
  unfold rateSeq rateN
  positivity

theorem rateSeq_limit (hc : 0 ≤ c) (k d : ℕ) :
    Tendsto (rateSeq c k d) atTop (𝓝 (wt c d)) := by
  apply ((Real.tendsto_one_add_div_pow_exp (-c)).mul
    ((desc_limit k d c).div_const (d.factorial:ℝ))).congr'
  filter_upwards [eventually_large c] with n hn
  unfold rateSeq rateN
  rw [density_val hc hn,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,neg_div,
    ← sub_eq_add_neg]
  have z : (d.factorial:ℝ) ≠ 0 := by positivity
  field_simp

def weight (c : ℝ) : Tree → ℝ
  | .tip => 1
  | .grow d b => wt c d * ∏ i, weight c (b i)
def massF (c : ℝ) (ts : List Tree) := (ts.map (weight c)).prod

theorem weight_nn (hc : 0 ≤ c) (t : Tree) : 0 ≤ weight c t := by
  induction t with
  | tip => simp [weight]
  | grow d b ih =>
    rw [weight]
    exact mul_nonneg (wt_nn hc _) (Finset.prod_nonneg fun i _ ↦ ih i)

theorem inductionF (P : List Tree → Prop) (a : P [])
    (t : ∀ ts, P ts → P (.tip::ts))
    (g : ∀ {d} (b : Fin d → Tree) ts, P (List.ofFn b ++ ts) → P (.grow d b :: ts))
    (ts : List Tree) : P ts := by
  have h (x : Tree) : ∀ ts, P ts → P (x::ts) := by
    induction x with
    | tip => exact t
    | grow d b ih =>
      intro ts ht
      apply g
      suffices ∀ l : List Tree, (∀ u ∈ l, ∀ vs, P vs → P (u::vs)) → P (l++ts) by
        apply this
        intro u hu
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
        exact ih i
      intro l
      induction l with
      | nil => exact fun _ ↦ ht
      | cons u l il =>
        intro m
        exact m u (by simp) _ (il (fun v hv ↦ m v (by simp [hv])))
  induction ts with
  | nil => exact a
  | cons u l ih => exact h u l ih
end Local
end LongCycles
