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


abbrev Slots (n : ℕ) := Fin n → ℕ

def test (p : Param) (f : Slots n → ℝ) (s : State n) :=
  f s.slots * boltz p.j s

def changeAt (x : Fin n) (k : ℕ) (s : Slots n) := fun y ↦ if y=x then k else s y

def isolate (p : Param) (x : Fin n) (f : Slots n → ℝ) (s : Slots n) :=
  p.R*f (changeAt x 0 s)+f (changeAt x 2 s)

def lower (s : Slots n) (a : Move n) := (act ⟨s,0⟩ a).slots
def step (p : Param) (e : Edge n) (f : Slots n → ℝ) (s : Slots n) :=
  total (moves p.K e) (fun a ↦ (mult ⟨s,0⟩ a : ℝ) * (f (lower s a)*E p.j (a.2:ℝ)))

theorem step_eq (p : Param) (e : Edge n) (f : Slots n → ℝ) (s : State n) :
    total (expand p.K e s) (test p f) = test p (step p e f) s := by
  simp only [expand,total_bind,branch,total_copies,test,boltz_act,step]
  rw [mul_comm _ (boltz p.j s),← total_mul]
  congr 1
  funext a
  change _ * (f (lower s.slots a) * (E p.j (a.2:ℝ) * _)) =
    _ * ((mult s a : ℝ) * _)
  ring

theorem step_iso (p : Param) (e : Edge n) (x : Fin n) (hx : x ∉ e.val)
    (f : Slots n → ℝ) : step p e (isolate p x f) = isolate p x (step p e f) := by
  funext s
  unfold isolate step
  rw [← total_mul,← total_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [endpoints,Sym2.mem_iff,not_or] at hx
  have nn : x ∉ a.1 := by
    simp [moves] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp [hx.1,hx.2]
  have eq (k) : lower (changeAt x k s) a = changeAt x k (lower s a) := by
    funext y
    by_cases h : y=x <;> simp [changeAt,lower,act,h,nn]
  have em (k) : mult ⟨changeAt x k s,0⟩ a = mult ⟨s,0⟩ a := by
    apply Finset.prod_congr rfl
    intro y hy
    simp [changeAt,show y ≠ x from fun h ↦ nn (h ▸ hy)]
  rw [eq,eq,em,em]
  ring


theorem init_sum (p : Param) (x : Fin n) (f : Slots n → ℝ) :
    total (start p.K n) (test p f) =
    ∑ V ∈ (Finset.univ.erase x).powerset,
      isolate p x f (cap V)*boltz p.j (initial p.K (insert x V)) := by
  rw [start,total,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  conv => lhs; rw [← Finset.insert_erase (Finset.mem_univ x),Finset.sum_powerset_insert
    (Finset.notMem_erase _ _),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro V hV
  have nx : x ∉ V := fun a ↦ Finset.notMem_erase x _ (Finset.mem_powerset.mp hV a)
  have e : boltz p.j (initial p.K V) =
      p.R * boltz p.j (initial p.K (insert x V)) := by
    unfold boltz initial Param.R E
    simp only [Finset.card_insert_of_notMem nx,← exp_add]
    congr 1
    push_cast
    ring
  have a : changeAt x 0 (cap V) = cap V := by
    funext y
    by_cases hy : y=x <;> simp [changeAt,hy,cap,nx]
  have b : changeAt x 2 (cap V) = cap (insert x V) := by
    funext y
    by_cases hy : y=x <;> simp [changeAt,hy,cap]
  simp only [Function.comp_apply,test,isolate,a,b,e]
  change f (cap V) * _ + f (cap (insert x V)) * _ = _
  ring

theorem run_iso (p : Param) (x : Fin n) (L : List (Edge n)) (hx : ∀ e ∈ L, x ∉ e.val)
    (f : Slots n → ℝ) :
    total (run p.K L) (test p (isolate p x f)) =
    (p.R+1)*total (run p.K L) (test p f) := by
  induction L generalizing f with
  | nil =>
    rw [run,init_sum p x,init_sum p x,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro V _
    have e (k l : ℕ) : changeAt x k (changeAt x l (cap V)) = changeAt x k (cap V) := by
      funext y
      by_cases hy : y=x <;> simp [changeAt,hy]
    simp only [isolate,e]
    ring
  | cons e L ih =>
    simp only [run,total_bind,step_eq,step_iso p e x (hx e (by simp))]
    exact ih (fun a ha ↦ hx a (by simp [ha])) _

def value (p : Param) (G : Graph n) (f : Slots n → ℝ) :=
  total (space p.K G) (test p f)

theorem value_iso (p : Param) (x : Fin n) (G : Graph n) (hx : ∀ e ∈ G, x ∉ e.val)
    (f : Slots n → ℝ) :
    value p G (isolate p x f) = (p.R+1)*value p G f :=
  run_iso p x (edges G).toList (fun e he ↦ hx e (by simpa using he)) f
end Local
end LongCycles
