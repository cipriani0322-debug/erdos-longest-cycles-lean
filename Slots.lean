module
public import Degree
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Matching
open scoped Classical
variable {n k K : ℕ} {G : Graph n} {H : Finset (Edge n)} {V : Finset (Fin n)}


structure State (n : ℕ) where
  slots : Fin n → ℕ
  energy : ℤ

abbrev Move (n : ℕ) := Finset (Fin n) × ℤ

def mult (s : State n) (a : Move n) := ∏ x ∈ a.1, s.slots x
def act (s : State n) (a : Move n) : State n :=
  ⟨fun x ↦ s.slots x - (if x ∈ a.1 then 1 else 0), s.energy + a.2⟩

theorem act_comm (s : State n) (a b : Move n) : act (act s a) b = act (act s b) a := by
  unfold act
  simp only [State.mk.injEq]
  exact ⟨funext fun x ↦ by omega, by omega⟩

theorem mult_all (s : State n) (a : Move n) :
    mult s a = ∏ x, if x ∈ a.1 then s.slots x else 1 := by
  simp [mult]

theorem mult_comm (s : State n) (a b : Move n) :
    mult s a * mult (act s a) b = mult s b * mult (act s b) a := by
  simp only [mult_all,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  unfold act
  by_cases ha : x ∈ a.1 <;> by_cases hb : x ∈ b.1 <;> simp [ha,hb]

def moves (K : ℕ) (e : Edge n) : List (Move n) :=
  [(∅,0),(∅,-2*((K:ℤ)+3)),({u e},-3),({v e},-3),({u e,v e},2*K)]

def branch (s : State n) (a : Move n) := List.replicate (mult s a) (act s a)
def expand (K : ℕ) (e : Edge n) (s : State n) := (moves K e).flatMap (branch s)

theorem expand_eq (K : ℕ) (e : Edge n) (s : State n) :
    expand K e s =
      [s,act s (∅,-2*((K:ℤ)+3))] ++
      List.replicate (s.slots (u e)) (act s ({u e},-3)) ++
      List.replicate (s.slots (v e)) (act s ({v e},-3)) ++
      List.replicate (s.slots (u e)*s.slots (v e)) (act s ({u e,v e},2*K)) := by
  have en : act s (∅,0) = s := by simp [act]
  simp [expand,moves,branch,mult,diff,en]

def total {α : Type} (L : List α) (f : α → ℝ) := (L.map f).sum

theorem total_bind {α β : Type} (L : List α) (k : α → List β) (f : β → ℝ) :
    total (L.flatMap k) f = total L (fun x ↦ total (k x) f) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [total,List.sum_append] at ih ⊢; exact ih

theorem total_copies {α : Type} (n : ℕ) (x : α) (f : α → ℝ) :
    total (List.replicate n x) f = n * f x := by
  simp [total,List.map_replicate,List.sum_replicate]

theorem total_add {α : Type} (L : List α) (f g : α → ℝ) :
    total L (fun x ↦ f x + g x) = total L f + total L g := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem total_mul {α : Type} (L : List α) (z : ℝ) (f : α → ℝ) :
    total L (fun x ↦ z * f x) = z * total L f := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add]

theorem total_swap {α β : Type} (L : List α) (R : List β) (f : α → β → ℝ) :
    total L (fun x ↦ total R (f x)) = total R (fun y ↦ total L (fun x ↦ f x y)) := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    change total R (f a) + total L _ = total R (fun y ↦ f a y + total L (fun x ↦ f x y))
    rw [ih,total_add]

theorem expand_comm (K : ℕ) (e d : Edge n) (s : State n) (f : State n → ℝ) :
    total (expand K e s) (fun t ↦ total (expand K d t) f) =
      total (expand K d s) (fun t ↦ total (expand K e t) f) := by
  simp only [expand,total_bind,branch,total_copies,← total_mul,← mul_assoc,← Nat.cast_mul]
  rw [total_swap]
  congr 1
  funext a
  congr 1
  funext b
  rw [mult_comm,act_comm]
end Matching
end LongCycles
