module
public import Shape
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


structure Q where
  a : ℝ
  b : ℝ
  c : ℝ

def Q.eval (w : Q) (f : ℕ → ℝ) := w.a*f 0+w.b*f 1+w.c*f 2
def Q.mass (w : Q) := w.a+w.b+w.c
def Q.mean (w : Q) := (w.b+2*w.c)/w.mass
def Q.ok (p : Param) (t : Tree) (w : Q) := 0 < w.mass ∧ Admits p t w.mean

def cert (p : Param) : List Tree → (List ℕ → ℝ) → Prop
  | [], f => 0 ≤ f []
  | t::ts, f => ∀ w : Q, w.ok p t → cert p ts (fun xs ↦ w.eval (fun k ↦ f (k::xs)))

theorem cert_mul {ts : List Tree} {f : List ℕ → ℝ} (h : cert p ts f)
    {a : ℝ} (ha : 0 ≤ a) : cert p ts (fun xs ↦ a*f xs) := by
  induction ts generalizing f with
  | nil => exact mul_nonneg ha h
  | cons t ts ih =>
    intro w hw
    convert ih (h w hw) using 1
    funext xs
    unfold Q.eval
    ring

def shift (p : Param) (l : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  (p.A+p.B*l)*f k+k*(p.B+p.D*l)*f (k-1)

def shifts (p : Param) (f : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [] => f
  | l::ls => shift p l (shifts p f ls)

def Q.up (w : Q) (z : ℝ) : Q := ⟨w.a+w.b*z,w.b+2*w.c*z,w.c⟩

theorem integrate_shift (p : Param) (w q : Q) (h : 0 < q.mass) (h' : 0 ≤ q.mean)
    (f : ℕ → ℝ) :
    q.eval (fun l ↦ w.eval (shift p l f)) =
      (q.mass*(p.A+p.B*q.mean)) * (w.up (p.send q.mean)).eval f := by
  have m : q.mass*q.mean = q.b+2*q.c := mul_div_cancel₀ _ h.ne'
  have z := p.denP h'
  simp only [Q.eval,shift,Q.up,Param.send]
  norm_num
  field_simp
  unfold Q.mass at m ⊢
  linear_combination
    -(p.B*(w.a*f 0+w.b*f 1+w.c*f 2)+p.D*(w.b*f 0+2*w.c*f 1))*m

def Q.fold (w : Q) (z : Fin d → ℝ) : Q :=
  ⟨w.a+w.b*S z+w.c*P2 z,w.b+2*w.c*S z,w.c⟩

theorem cons_S (z : ℝ) (a : Fin d → ℝ) :
    S (Fin.cons z a) = z + S a := by simp [S,Fin.sum_univ_succ]

theorem cons_P (z : ℝ) (a : Fin d → ℝ) :
    P2 (Fin.cons z a) = P2 a + 2*z*S a := by
  rw [pair_sum,pair_sum,Fin.sum_univ_succ,cons_S]
  simp only [Fin.cons_zero,Fin.cons_succ,add_sub_cancel_left]
  have e : ∑ i, (z + S a - a i)*a i = z*S a + ∑ i, (S a-a i)*a i := by
    rw [show z*S a = ∑ i, z*a i by rw [S,Finset.mul_sum],← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  ring

theorem fold_succ (w : Q) (z : ℝ) (a : Fin d → ℝ) :
    w.fold (Fin.cons z a) = (w.up z).fold a := by
  simp only [Q.fold,Q.up,cons_S,cons_P,Q.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

def starTest (p : Param) (w : Q) (d : ℕ) (f : List ℕ → ℝ) (xs : List ℕ) :=
  w.eval (shifts p (fun k ↦ f (k :: xs.drop d)) (xs.take d))

theorem cert_star {b : Fin d → Tree} {ts : List Tree} {f : List ℕ → ℝ} (w : Q)
    (h : ∀ m : Fin d → ℝ, (∀ i, Admits p (b i) (m i)) →
      cert p ts (fun xs ↦ (w.fold (p.send ∘ m)).eval (fun k ↦ f (k::xs)))) :
    cert p (List.ofFn b ++ ts) (starTest p w d f) := by
  induction d generalizing w with
  | zero =>
    have g := h (fun _ ↦ 0) (fun i ↦ Fin.elim0 i)
    unfold starTest
    simpa [shifts,Q.fold,S,P2,Q.eval] using g
  | succ d ih =>
    rw [List.ofFn_succ,List.cons_append,cert]
    intro q hq
    have r := hq.2.range.1
    have hp := mul_pos hq.1 (p.denP r)
    have e : (fun xs ↦ q.eval (fun k ↦ starTest p w (d+1) f (k::xs))) =
        fun xs ↦ q.mass*(p.A+p.B*q.mean)*starTest p (w.up (p.send q.mean)) d f xs := by
      funext xs
      simp only [starTest,List.drop_succ_cons,List.take_succ_cons,shifts]
      exact integrate_shift p w q hq.1 r _
    rw [e]
    apply cert_mul _ hp.le
    apply ih
    intro m hm
    have hh := h (Fin.cons q.mean m) (by
      intro i
      cases i using Fin.cases with
      | zero => exact hq.2
      | succ i => simpa using hm i)
    have ee : p.send ∘ (Fin.cons q.mean m : Fin (d+1) → ℝ) =
        Fin.cons (p.send q.mean) (p.send ∘ m) := by
      funext i
      cases i using Fin.cases <;> simp
    rwa [ee,fold_succ] at hh

def root (p : Param) : Q := ⟨p.R,0,1⟩
theorem cert_grow {b : Fin d → Tree} {ts : List Tree} {f : List ℕ → ℝ}
    (h : cert p (.grow d b :: ts) f) :
    cert p (List.ofFn b ++ ts) (starTest p (root p) d f) := by
  apply cert_star
  intro m hm
  apply h
  have e : ((root p).fold (p.send ∘ m)).mass = doubleSum p.K p.j (p.send ∘ m) := by
    unfold Q.mass Q.fold root doubleSum S P2 Param.R
    dsimp
    ring
  constructor
  · rw [e]
    have nn (i) : 0 ≤ (p.send ∘ m) i := (p.sendP (hm i).range.1).le
    exact (add_pos (zero_lt_one.trans_le (single_ge nn)) (posE ..)).trans_le
      (double_ge p.K p.j nn)
  · rw [Q.mean,e,show ((root p).fold (p.send ∘ m)).b+2*((root p).fold (p.send ∘ m)).c =
      2*singleSum (p.send ∘ m) by simp [Q.fold,root,singleSum,S]; ring]
    exact Admits.step hm
end Local
end LongCycles
