module
public import Kernel
public import Isolate
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


abbrev VList (n : ℕ) := List (Fin n)
def star (x : Fin n) (Y : VList n) : Graph n := {e | ∃ y ∈ Y, e.val = s(x,y)}

theorem star_in {x : Fin n} {Y : VList n} {e : Edge n} (he : e ∈ star x Y) :
    x ∈ e.val := by
  obtain ⟨_,_,eq⟩ := he
  simp [eq]

def link (x y : Fin n) (h : x ≠ y) : Edge n :=
  ⟨s(x,y), by simpa [Sym2.mem_diagSet] using h⟩

theorem mem_star {x y : Fin n} {Y : VList n} (h : x ≠ y) :
    link x y h ∈ star x Y ↔ y ∈ Y := by
  simp [star,link,h.symm]

theorem shift_comm (p : Param) (a : ℕ) (as : List ℕ) (f : ℕ → ℝ) :
    shifts p (shift p a f) as = shift p a (shifts p f as) := by
  induction as with
  | nil => rfl
  | cons b bs ih =>
    rw [shifts,shifts,ih]
    funext k
    unfold shift
    ring

def view (x : Fin n) (Z : VList n) (f : ℕ → List ℕ → ℝ) (s : Slots n) :=
  f (s x) (Z.map s)

theorem step_view (p : Param) {e : Edge n} (x y : Fin n) (Z : VList n)
    (he : e.val = s(x,y)) (hx : x ∉ Z) (hy : y ∉ Z)
    (f : ℕ → List ℕ → ℝ) (s : Slots n) :
    step p e (view x Z f) s = shift p (s y) (fun k ↦ f k (Z.map s)) (s x) := by
  have m (a : Move n) (h : ∀ z ∈ Z, z ∉ a.1) :
      view x Z f (lower s a) = f (lower s a x) (Z.map s) := by
    unfold view
    congr 1
    exact List.map_congr_left fun z hz ↦ by simp [lower,act,h z hz]
  have g (z) (hz : z ∈ Z) : z ≠ x ∧ z ≠ y :=
    ⟨fun e ↦ hx (e ▸ hz),fun e ↦ hy (e ▸ hz)⟩
  rw [endpoints,Sym2.eq_iff] at he
  have ne := diff e
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [step,moves,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;>
    simp only [m (∅, -2*((p.K:ℤ)+3)) (by simp),m (∅,0) (by simp),
      m ({u e},-3) (by intros z hz; simp [(g z hz).1,(g z hz).2]),
      m ({v e},-3) (by intros z hz; simp [(g z hz).1,(g z hz).2]),
      m ({u e,v e},2*p.K) (by intros z hz; simp [(g z hz).1,(g z hz).2])] <;>
    simp [lower,act,shift,Param.A,Param.B,Param.D,M,mult,ne,ne.symm,E] <;> ring

theorem star_value (p : Param) {G : Graph n} {x : Fin n} (Y Z : VList n)
    (hg : ∀ e ∈ G, x ∉ e.val) (nd : (x::(Y++Z)).Nodup) (f : ℕ → List ℕ → ℝ) :
    value p (star x Y ∪ G) (view x Z f) =
    value p G (fun s ↦ shifts p (fun k ↦ f k (Z.map s)) (Y.map s) (s x)) := by
  induction Y generalizing Z f with
  | nil => simp [star,shifts]; rfl
  | cons y Y ih =>
    simp only [List.cons_append,List.nodup_cons,List.mem_cons,List.mem_append,not_or] at nd
    have nx := nd.1.1
    let e := link x y nx
    have he : e ∉ star x Y ∪ G := by
      rintro (h|h)
      · exact nd.2.1.1 ((mem_star nx).mp h)
      · exact hg e h (by simp [e,link])
    have eq : star x (y::Y) ∪ G = insert e (star x Y ∪ G) := by
      ext a
      have b : a.val = s(x,y) ↔ a=e := ⟨fun h ↦ Subtype.ext h,fun h ↦ h ▸ (show e.val = s(x,y) by rfl)⟩
      simp [star,b,or_assoc]
    let g := fun k (l : List ℕ) ↦ shift p (l.headD 0) (fun a ↦ f a l.tail) k
    have nd' : (x::(Y++y::Z)).Nodup := by
      have q : (x::y::(Y++Z)).Nodup := by simpa [List.mem_append,not_or] using nd
      exact (List.Perm.cons x List.perm_middle.symm).nodup_iff.mp q
    calc
      _ = value p (star x Y ∪ G) (view x (y::Z) g) := by
        rw [eq,value,total_insert _ he]
        simp only [step_eq]
        have h : step p e (view x Z f) = view x (y::Z) g :=
          funext fun s ↦ step_view p x y Z rfl nd.1.2.2 nd.2.1.2 f s
        rw [h]; rfl
      _ = _ := by
        rw [ih _ nd' g]
        simp only [g,List.map_cons,List.headD_cons,List.tail_cons,shift_comm,shifts]
end Local
end LongCycles
