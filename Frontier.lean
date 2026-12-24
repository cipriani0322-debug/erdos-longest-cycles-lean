module
public import Markov
public import Edit
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

universe u

/-- Only the existence of the mean limits from Proposition 2.1. -/
def MeanLimits (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ i : ℕ, ∀ c : ℝ, 1 < c → Tendsto (fun n ↦ meanF i n c) atTop (𝓝 (f i c))

theorem F_change {n K : ℕ} (hk : 1 ≤ K) :
    BoundedChange (fun G : Graph n ↦ (F K G:ℝ)) (4*K) := by
  intro e G
  have lo : (F K G:ℝ) ≤ F K (insert e G) := by
    exact_mod_cast F_mono (K := K) (Set.subset_insert e G)
  have hi : (F K (insert e G):ℝ) ≤ F K G + 4*(K:ℝ) := by
    exact_mod_cast edit_bound hk G e
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith

theorem fixed_of_mean {f : ℕ → ℝ → ℝ} (h : MeanLimits f) : FixedLimits f := by
  intro i c hc
  refine ⟨h i c hc, ?_⟩
  intro ε he
  have ep : 0 < ε/2 := by positivity
  obtain ⟨a,ha,hh⟩ := concentration (by linarith : 0 ≤ c)
    (by positivity : (0:ℝ) < 4*((i+2:ℕ):ℝ)) ep
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_large c, Metric.tendsto_nhds.mp (h i c hc) (ε/2) ep]
    with n hn hd
  have np : (0:ℝ) < n := by linarith
  let Y := fun G : Graph n ↦ (F (i+2) G:ℝ)
  let E := ∫ G, Y G ∂bin n c
  rw [Real.dist_eq,abs_lt] at hd
  change - (ε/2) < E/n - f i c ∧ E/n - f i c < ε/2 at hd
  have h1 := (lt_div_iff₀ np).mp (show f i c-ε/2 < E/n by linarith)
  have h2 := (div_lt_iff₀ np).mp (show E/n < f i c+ε/2 by linarith)
  apply le_trans _ (hh n hn Y (F_change (by omega)))
  refine measureReal_mono ?_
  intro G hg
  change ε*n < |Y G - n*f i c| at hg
  change ε/2*n < |Y G-E|
  rw [lt_abs] at hg ⊢
  rcases hg with a | b
  · left; linarith
  · right; linarith

/-- The three outstanding inputs. All relate to the same deterministic family f. -/
theorem from_frontier {f : ℕ → ℝ → ℝ}
    (m : MeanLimits f) (s : UniformSlopes f) (j : Joining f) : Theorem12.{u} :=
  assemble (fixed_of_mean m) s j

#print axioms F_change
#print axioms fixed_of_mean
#print axioms from_frontier
end LongCycles
