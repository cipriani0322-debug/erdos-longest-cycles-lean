module
public import Star
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


inductive Forest : Graph n → List Tree → VList n → VList n → Prop
  | nil {G P} : Forest G [] [] P
  | tip {x G ts V P} (h : Forest G ts V (x::P)) :
      Forest G (.tip::ts) (x::V) P
  | grow {d : ℕ} {b : Fin d → Tree} {x G ts V P} (Y : Finset (Fin n))
      (len : Y.card = d)
      (hg : ∀ e ∈ G, x ∉ e.val)
      (nd : (x::(Y.toList++(V++P))).Nodup)
      (h : Forest G (List.ofFn b ++ ts) (Y.toList++V) P) :
      Forest (star x Y.toList ∪ G) (.grow d b::ts) (x::V) P

def seen (V P : VList n) (f : List ℕ → List ℕ → ℝ) (s : Slots n) := f (V.map s) (P.map s)

theorem point_cert {k : ℕ} (hk : k ≤ 2) {ts : List Tree} {f : List ℕ → ℝ}
    (h : cert p (.tip::ts) f) : cert p ts (fun xs ↦ f (k::xs)) := by
  interval_cases k
  · simpa [Q.eval] using h ⟨1,0,0⟩ (by
      constructor
      · norm_num [Q.mass]
      · apply Admits.tip; norm_num [Q.mean,Q.mass])
  · simpa [Q.eval] using h ⟨0,1,0⟩ (by
      constructor
      · norm_num [Q.mass]
      · apply Admits.tip; norm_num [Q.mean,Q.mass])
  · simpa [Q.eval] using h ⟨0,0,1⟩ (by
      constructor
      · norm_num [Q.mass]
      · apply Admits.tip; norm_num [Q.mean,Q.mass])


theorem seen_grow (p : Param) (x : Fin n) (G : Graph n) (Y V P : VList n)
    (hg : ∀ e ∈ G, x ∉ e.val) (nd : (x::(Y++(V++P))).Nodup)
    (f : List ℕ → List ℕ → ℝ) :
    (p.R+1)*value p (star x Y ∪ G) (seen (x::V) P f) =
      value p G (seen (Y++V) P (fun xs ys ↦ starTest p (root p) Y.length
        (fun zs ↦ f zs ys) xs)) := by
  let g := fun k (l : List ℕ) ↦ f (k::l.take V.length) (l.drop V.length)
  have e (s : Slots n) (k) : g k ((V++P).map s) = f (k::V.map s) (P.map s) := by
    unfold g
    rw [List.map_append,show V.length = (V.map s).length by simp,List.take_left,List.drop_left]
  have vf : seen (x::V) P f = view x (V++P) g := funext fun s ↦ (e s _).symm
  rw [vf,star_value p Y (V++P) hg nd,← value_iso p x G hg]
  congr 1
  funext s
  have same (W : VList n) (nw : x ∉ W) (k) : W.map (changeAt x k s) = W.map s :=
    List.map_congr_left fun y hy ↦ by simp [changeAt,show y ≠ x from fun h ↦ nw (h ▸ hy)]
  have nn := List.nodup_cons.mp nd |>.1
  rw [List.mem_append,not_or] at nn
  simp only [isolate,same Y nn.1,same (V++P) nn.2,e,seen,starTest]
  rw [List.map_append]
  rw [show Y.length = (Y.map s).length by simp,List.take_left,List.drop_left]
  simp [root,Q.eval,changeAt]

theorem Forest.nonneg {G : Graph n} {ts : List Tree} {V P : VList n}
    (h : Forest G ts V P) (f : List ℕ → List ℕ → ℝ)
    (hf : ∀ ys : List ℕ, (∀ k ∈ ys, k ≤ 2) → cert p ts (fun xs ↦ f xs ys)) :
    0 ≤ value p G (seen V P f) := by
  induction h generalizing f with
  | @nil G P =>
    apply List.sum_nonneg
    intro a ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    apply mul_nonneg _ (exp_pos _).le
    apply hf (P.map s.slots)
    intro k hk
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hk
    exact bnd p.K (edges G).toList s hs x
  | @tip x G ts V P _ ih =>
    apply ih (fun xs ys ↦ f (ys.headD 0::xs) ys.tail)
    intro ys hy
    refine point_cert (f := fun xs ↦ f xs ys.tail) (k := ys.headD 0) ?_ ?_
    · cases ys with
      | nil => simp
      | cons k ys => exact hy k (by simp)
    · exact hf _ (fun k hk ↦ hy k (List.mem_of_mem_tail hk))
  | @grow d b x G ts V P Y len hg nd _ ih =>
    apply nonneg_of_mul_nonneg_right _ (show 0 < p.R+1 by linarith [p.Rp])
    rw [seen_grow p x G Y.toList V P hg nd]
    apply ih
    intro ys hy
    rw [Finset.length_toList,len]
    exact cert_grow (hf ys hy)
end Local
end LongCycles
