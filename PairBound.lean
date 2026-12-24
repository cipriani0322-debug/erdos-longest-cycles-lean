module
public import Forest
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


def triple (x y : ℝ) : Moments := (x,y,x*y)
def aff (a b c d : ℝ) (z : Moments) := a+b*z.1+c*z.2.1+d*z.2.2

theorem affine_cert {t r : Tree} {a b c d : ℝ}
    (h : ∀ x y, Admits p t x → Admits p r y → 0 ≤ aff a b c d (triple x y)) :
    cert p [t,r] (fun xs ↦ aff a b c d (triple (xs.headD 0) (xs.tail.headD 0))) := by
  intro q hq w hw
  rw [cert]
  have z := mul_nonneg (mul_pos hq.1 hw.1).le (h q.mean w.mean hq.2 hw.2)
  have e := hq.1
  have f := hw.1
  unfold Q.mean at z
  simp [Q.eval,aff,triple]
  unfold aff triple at z
  dsimp at z
  field_simp at z
  unfold Q.mass at z
  linarith only [z]

variable {i : ℕ} {G : Graph n} {e : Edge n} {t r : Tree}
def par (i j : ℕ) : Param := ⟨i+2,j⟩

theorem Forest.affine (H : Forest G [t,r] [u e,v e] []) (a b c d : ℝ)
    (h : ∀ x y, Admits (par i j) t x → Admits (par i j) r y → 0 ≤ aff a b c d (triple x y)) :
    0 ≤ aff a b c d (moments i j e G) := by
  have g := H.nonneg (p := par i j)
    (fun xs _ ↦ aff a b c d (triple (xs.headD 0) (xs.tail.headD 0)))
    (fun _ _ ↦ affine_cert h)
  have zp := (states i G).Z_pos j
  apply nonneg_of_mul_nonneg_right _ zp
  unfold aff moments moment weighted
  dsimp
  rw [mul_comm ((states i G).Z j),add_mul,add_mul,add_mul,mul_assoc b,mul_assoc c,mul_assoc d,
    div_mul_cancel₀ _ zp.ne',div_mul_cancel₀ _ zp.ne',div_mul_cancel₀ _ zp.ne',sum_states]
  unfold value test seen at g
  simp only [List.map_cons,List.map_nil,List.headD_cons,List.tail_cons,
    aff,triple,par,add_mul,mul_assoc,total_add,total_mul] at g
  simp only [free,mul_assoc]
  linarith only [g]


theorem Forest.dist_le (H : Forest G [t,r] [u e,v e] []) {l : ℕ}
    (ht : depth t (l+1)) (hr : depth r (l+1)) (i j : ℕ) :
    dist (moments i j e G) (triple (refVal (par i j) t) (refVal (par i j) r)) ≤
      8*ratioErr (par i j) l := by
  let p := par i j
  let X := refVal p t
  let Y := refVal p r
  let B := 8*ratioErr p l
  have aux (x y : ℝ) (hx : Admits p t x) (hy : Admits p r y) :
      -B ≤ x-X ∧ x-X ≤ B ∧ -B ≤ y-Y ∧ y-Y ≤ B ∧ -B ≤ x*y-X*Y ∧ x*y-X*Y ≤ B := by
    have u : |x-X| ≤ 2*ratioErr p l := close ht hx
    have v : |y-Y| ≤ 2*ratioErr p l := close hr hy
    have a : x ∈ Set.Icc (0:ℝ) 2 := hx.range
    have b : Y ∈ Set.Icc (0:ℝ) 2 := (admits_ref p r).range
    have k : |x*y-X*Y| ≤ B := by
      rw [show x*y-X*Y = x*(y-Y)+(x-X)*Y by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_of_nonneg a.1,abs_of_nonneg b.1]
      unfold B
      linarith only [mul_le_mul a.2 v (abs_nonneg _) (by norm_num),
        mul_le_mul u b.2 b.1 (by have := ratio_pos p l; positivity)]
    exact ⟨by unfold B; linarith [abs_le.mp u,ratio_pos p l],
      by unfold B; linarith [abs_le.mp u,ratio_pos p l],
      by unfold B; linarith [abs_le.mp v,ratio_pos p l],
      by unfold B; linarith [abs_le.mp v,ratio_pos p l],abs_le.mp k⟩
  change dist (moments i j e G) (triple X Y) ≤ B
  simp only [Prod.dist_eq,max_le_iff,Real.dist_eq,abs_le,triple]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have hh := H.affine (i := i) (j := j) (B-X) 1 0 0 (by
      intro x y hx hy
      simp only [aff,triple]
      linarith only [aux x y hx hy])
    simp only [aff] at hh
    linarith only [hh]
  · have hh := H.affine (i := i) (j := j) (B+X) (-1) 0 0 (by
      intro x y hx hy
      simp only [aff,triple]
      linarith only [aux x y hx hy])
    simp only [aff] at hh
    linarith only [hh]
  · have hh := H.affine (i := i) (j := j) (B-Y) 0 1 0 (by
      intro x y hx hy
      simp only [aff,triple]
      linarith only [aux x y hx hy])
    simp only [aff] at hh
    linarith only [hh]
  · have hh := H.affine (i := i) (j := j) (B+Y) 0 (-1) 0 (by
      intro x y hx hy
      simp only [aff,triple]
      linarith only [aux x y hx hy])
    simp only [aff] at hh
    linarith only [hh]
  · have hh := H.affine (i := i) (j := j) (B-X*Y) 0 0 1 (by
      intro x y hx hy
      simp only [aff,triple]
      linarith only [aux x y hx hy])
    simp only [aff] at hh
    linarith only [hh]
  · have hh := H.affine (i := i) (j := j) (B+X*Y) 0 0 (-1) (by
      intro x y hx hy
      simp only [aff,triple]
      linarith only [aux x y hx hy])
    simp only [aff] at hh
    linarith only [hh]
end Local
end LongCycles
