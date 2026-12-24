module
public import Explore
public import PairBound
public import Pattern
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


variable {i r : ℕ}
abbrev Pair (r : ℕ) := Pattern r × Pattern r
def both (z : Pair r) (e : Edge n) (G : Graph n) :=
  Forest G [z.1.val,z.2.val] [u e,v e] []
def probW (c : ℝ) (z : Pair r) := weight c z.1.val * weight c z.2.val

theorem both_unique {z w : Pair r} {e : Edge n} {G : Graph n}
    (a : both z e G) (b : both w e G) : z = w := by
  have eq := Forest.unique (l := [r,r]) a b
    (.cons z.1.level (.cons z.2.level .nil))
    (.cons w.1.level (.cons w.2.level .nil))
  simp only [List.cons.injEq] at eq
  exact Prod.ext (Pattern.ext eq.1) (Pattern.ext eq.2.1)

def cost (g : Pair r → ℝ) (e : Edge n) (G : Graph n) (z : Pair r) :=
  hit [z.1.val,z.2.val] [u e,v e] [] G * g z

theorem cost_bound (U : Finset (Pair r)) (g : Pair r → ℝ) (e : Edge n) (G : Graph n)
    {y : ℝ} (yp : 0 ≤ y) (h : ∀ z, both z e G → g z ≤ y) :
    ∑ z ∈ U, cost g e G z ≤ y := by
  by_cases a : ∃ z ∈ U, both z e G
  · obtain ⟨z,hz,he⟩ := a
    rw [Finset.sum_eq_single_of_mem z hz]
    · simpa [cost,hit,show Forest G _ _ _ from he] using h z he
    · intro w _ ne
      have neg : ¬ both w e G := fun b ↦ ne (both_unique b he)
      unfold both at neg
      simp [cost,hit,neg]
  · push Not at a
    rw [Finset.sum_eq_zero]
    · exact yp
    · intro z hz
      have neg := a z hz
      unfold both at neg
      simp [cost,hit,neg]

theorem avg_cost (q : I) (S : Finset (Edge n)) (U : Finset (Pair r))
    (g : Pair r → ℝ) (e : Edge n) :
    avg q S (fun G ↦ ∑ z ∈ U, cost g e G z) =
      ∑ z ∈ U, avg q S (hit [z.1.val,z.2.val] [u e,v e] []) * g z := by
  simp only [avg_sum,cost,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem cardE (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  simpa using edgeCount n

theorem test_bound {f : Moments → ℝ} {a : ℝ} (hn : 2 ≤ n)
    (h : ∀ e : Edge n, a ≤ avg (density n c) (Finset.univ.erase e)
      (fun G ↦ f (moments i j e G))) : a ≤ (gadget i).test j n c f := by
  have hn' : 0 < (n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [Gadget.test,le_div_iff₀ hn']
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) fun e _ ↦ h e)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,cardE,mul_comm]

theorem finite_lower (hc : 0 ≤ c) (U : Finset (Pair r))
    (f : Moments → ℝ) (f0 : ∀ z, box z → 0 ≤ f z)
    (g : Pair r → ℝ) (g0 : ∀ z, 0 ≤ g z)
    (h : ∀ {n} (e : Edge n) (G : Graph n) z, both z e G → g z ≤ f (moments i j e G))
    {a : ℝ} (ha : a < ∑ z ∈ U, probW c z * g z) :
    ∀ᶠ n in atTop, a < (gadget i).test j n c f := by
  choose b hb using fun z : Pair r ↦ pair_lower hc z.1.val z.2.val
  have cv : Tendsto (fun n ↦ ∑ z ∈ U, b z n*g z) atTop
      (𝓝 (∑ z ∈ U, probW c z*g z)) :=
    tendsto_finsetSum _ fun z _ ↦ (hb z).1.mul_const _
  filter_upwards [eventually_ge_atTop 2,cv.eventually_const_lt ha] with n hn hn'
  refine hn'.trans_le (test_bound hn fun e ↦ ?_)
  refine le_trans (Finset.sum_le_sum (fun z _ ↦
    mul_le_mul_of_nonneg_right ((hb z).2 n e) (g0 z))) ?_
  rw [← avg_cost]
  exact avg_mono_on _ _ _ _ fun T _ ↦ cost_bound _ _ _ _ (f0 _ (box_moments ..)) (h e T)
end Local
end LongCycles
