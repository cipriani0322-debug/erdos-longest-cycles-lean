module
public import RecStep
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


inductive Tree
  | tip
  | grow (d : ℕ) (kids : Fin d → Tree)

def depth : Tree → ℕ → Prop
  | .tip, h => h = 0
  | .grow _ b, h => 0 < h ∧ ∀ i, depth (b i) (h-1)

def center (p : Param) : Tree → ℝ
  | .tip => (p.K : ℝ)
  | .grow _ b => warm p.K p.j (fun i ↦ center p (b i))

def refVal (p : Param) (t : Tree) := unmatched p.K p.j (center p t)

inductive Admits (p : Param) : Tree → ℝ → Prop where
  | tip {a} (h : a ∈ Set.Icc (0:ℝ) 2) : Admits p .tip a
  | step {d : ℕ} {b : Fin d → Tree} {a : Fin d → ℝ} (h : ∀ i, Admits p (b i) (a i)) :
      Admits p (.grow d b) (p.update a)

theorem admits_ref (p : Param) (t : Tree) : Admits p t (refVal p t) := by
  induction t with
  | tip =>
    apply Admits.tip
    simp [refVal,center,unmatched]

  | grow d b ih =>
    rw [refVal,center,p.update_log]
    exact Admits.step ih

theorem Admits.range {t : Tree} {a : ℝ} (h : Admits p t a) : a ∈ Set.Icc (0:ℝ) 2 := by
  induction h with
  | tip e => exact e
  | @step d b a _ ih =>
    have q := p.update_range a (fun i ↦ (ih i).1)
    exact ⟨q.1.le,q.2⟩

def startErr (p : Param) := p.send 2 / p.send 0
def ratioErr (p : Param) (r : ℕ) := p.rate^r * startErr p

theorem ratio_pos (p : Param) (r : ℕ) : 0 ≤ ratioErr p r :=
  mul_nonneg (pow_nonneg p.rate_ok.1 _) (div_nonneg (p.sendP (by norm_num : (0:ℝ) ≤ 2)).le
    (p.sendP le_rfl).le)

theorem ratio_tends (p : Param) : Tendsto (ratioErr p) atTop (𝓝 0) := by
  unfold ratioErr
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    p.rate_ok.1 p.rate_ok.2).mul_const (startErr p)

theorem first_cmp {x y : ℝ} (p : Param) (hx : x ∈ Set.Icc (0:ℝ) 2)
    (hy : y ∈ Set.Icc (0:ℝ) 2) : p.send x ≤ (1+ratioErr p 0)*p.send y := by
  rw [ratioErr,pow_zero,one_mul]
  apply le_trans (p.send_mono hx.1 hx.2)
  have t := p.sendP (by norm_num : (0:ℝ) ≤ 2)
  have z := p.sendP (le_refl (0:ℝ))
  calc
    _ = startErr p*p.send 0 := (div_mul_cancel₀ _ z.ne').symm
    _ ≤ _ := mul_le_mul (by unfold startErr; linarith) (p.send_mono le_rfl hy.1) z.le
      (add_nonneg zero_le_one (div_nonneg t.le z.le))

theorem decay {r : ℕ} {t : Tree} (dt : depth t (r+1))
    {x y : ℝ} (hx : Admits p t x) (hy : Admits p t y) :
    x ≤ (1+ratioErr p r)*y := by
  induction r generalizing t x y with
  | zero =>
    cases hx with
    | tip => simp [depth] at dt
    | step h =>
      cases hy with
      | step g =>
        exact p.update_cmp (fun i ↦ (h i).range.1) (fun i ↦ (g i).range.1)
          (le_add_of_nonneg_right (ratio_pos _ _))
          (fun i ↦ first_cmp p (h i).range (g i).range)
          (fun i ↦ first_cmp p (g i).range (h i).range)
  | succ r ih =>
    cases hx with
    | tip => simp [depth] at dt
    | step h =>
      cases hy with
      | step g =>
        rw [depth] at dt
        rw [show ratioErr p (r+1) = p.rate*ratioErr p r by unfold ratioErr; rw [pow_succ]; ring]
        exact p.contract (fun i ↦ (h i).range) (fun i ↦ (g i).range) (ratio_pos _ _)
          (fun i ↦ ih (dt.2 i) (h i) (g i)) (fun i ↦ ih (dt.2 i) (g i) (h i))

theorem close {r : ℕ} {t : Tree} (dt : depth t (r+1)) {x : ℝ} (hx : Admits p t x) :
    |x - refVal p t| ≤ 2 * ratioErr p r := by
  have hr := admits_ref p t
  have a := ratio_pos p r
  rw [abs_le]
  constructor <;> nlinarith [decay dt hx hr,decay dt hr hx,hx.range.2,hr.range.2]
end Local
end LongCycles
