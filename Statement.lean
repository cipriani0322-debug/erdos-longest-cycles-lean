module
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

/-- Undirected edges on Fin n, with the diagonal removed. -/
abbrev Edge (n : ℕ) := ↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)
abbrev Graph (n : ℕ) := Set (Edge n)

theorem edgeCount (n : ℕ) : (Set.univ : Set (Edge n)).ncard = n.choose 2 := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl, Fintype.card_fin]

variable {n k : ℕ}

def adj (G : Graph n) (a b : Fin n) : Prop :=
  ∃ e ∈ G, e.val = s(a,b)

/-- An ordered list of k distinct vertices with the k-1 prescribed edges. -/
def Path (G : Graph n) (v : Fin k ↪ Fin n) : Prop :=
  ∀ i : ℕ, ∀ hi : i+1 < k, adj G (v ⟨i, by omega⟩) (v ⟨i+1, hi⟩)

def Cycle (G : Graph n) (v : Fin k ↪ Fin n) : Prop :=
  Path G v ∧ ∃ h : 3 ≤ k, adj G (v ⟨k-1, by omega⟩) (v ⟨0, by omega⟩)

open scoped Classical in
def best (n : ℕ) (q : ℕ → Prop) : ℕ :=
  ((Finset.range (n+1)).filter q).sup id

def P (G : Graph n) := best n (fun k ↦ ∃ v : Fin k ↪ Fin n, Path G v)
def L (G : Graph n) := best n (fun k ↦ ∃ v : Fin k ↪ Fin n, Cycle G v)

theorem best_spec (n : ℕ) (q : ℕ → Prop) :
    best n q ≤ n ∧ (best n q > 0 → q (best n q)) := by
  classical
  unfold best
  constructor
  · apply Finset.sup_le
    intro i hi
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  · let s := (Finset.range (n+1)).filter q
    change s.sup id > 0 → q (s.sup id)
    intro h
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup s hs id
      rw [he]
      exact (Finset.mem_filter.mp hi).2
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs] at h

theorem best_ge {q : ℕ → Prop} (hk : k ≤ n) (h : q k) : k ≤ best n q := by
  classical
  unfold best
  exact Finset.le_sup (f := id) (b := k) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), h⟩)

theorem L_le_P (G : Graph n) : L G ≤ P G := by
  unfold L P
  generalize hq : (fun k ↦ ∃ v : Fin k ↪ Fin n, Cycle G v) = q
  rcases Nat.eq_zero_or_pos (best n q) with h | h
  · rw [h]; exact Nat.zero_le _
  apply best_ge (best_spec n q).1
  have aux := (best_spec n q).2 h
  rw [← hq] at aux ⊢
  obtain ⟨v,hv⟩ := aux
  exact ⟨v,hv.1⟩

theorem P_le_n (G : Graph n) : P G ≤ n :=
  (best_spec n _).1

/-- The default on the finitely many inadmissible sizes is chosen as zero. -/
def density (n : ℕ) (c : ℝ) : I :=
  if h : c / n ∈ Set.Icc (0:ℝ) 1 then ⟨c / n, h⟩ else 0

theorem density_val {c : ℝ} (hc : 0 ≤ c) (hn : c < n) :
    (density n c : ℝ) = c/n := by
  have hn' : (0:ℝ) < n := lt_of_le_of_lt hc hn
  have h : c / n ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hn').mpr hn.le⟩
  simp [density, h]

def bin (n : ℕ) (c : ℝ) : Measure (Graph n) := setBer(Set.univ, density n c)
instance (n : ℕ) (c : ℝ) : IsProbabilityMeasure (bin n c) := by unfold bin; infer_instance

def size (n : ℕ) (c : ℝ) : ℕ := ⌊c * n / 2⌋₊
def slice (n : ℕ) (c : ℝ) := {G : Graph n | G.ncard = size n c}

/- On all sufficiently large sizes this is the uniform law on the slice, see Transfer. -/
open scoped Classical in
def fixed (n : ℕ) (c : ℝ) : Measure (Graph n) :=
  if bin n c (slice n c) = 0 then Measure.dirac ∅
  else cond (bin n c) (slice n c)

instance (n : ℕ) (c : ℝ) : IsProbabilityMeasure (fixed n c) := by
  unfold fixed
  split
  · infer_instance
  · rename_i h
    exact cond_isProbabilityMeasure h

def obs (G : Graph n) : ℝ × ℝ := ((L G : ℝ)/n, (P G : ℝ)/n)

def Bad (n : ℕ) (x ε : ℝ) : Set (Graph n) := {G | ε ≤ dist (obs G) (x,x)}

def Both (ν : ∀ n, Measure (Graph n)) (x : ℝ) : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ n, Ω → Graph n), (∀ n, Measurable (X n)) →
    (∀ᶠ n in atTop, μ.map (X n) = ν n) →
    TendstoInMeasure μ (fun n ω ↦ obs (X n ω)) atTop (fun _ ↦ (x,x)) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ obs (X n ω)) atTop (𝓝 (x,x))

def Slopes (φ : ℝ → ℝ) : Prop :=
  ∀ l u : ℝ, 1 < l → l ≤ u → ∃ d D : ℝ, 0 < d ∧ d ≤ D ∧
    ∀ a b : ℝ, l ≤ a → a ≤ b → b ≤ u →
      d * (b-a) ≤ φ b - φ a ∧ φ b - φ a ≤ D * (b-a)

def Profile (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Ici 0) ∧ (∀ c, 0 ≤ c → 0 ≤ φ c ∧ φ c < 1) ∧
  (∀ c, 0 ≤ c → c ≤ 1 → φ c = 0) ∧ Tendsto φ atTop (𝓝 1) ∧ Slopes φ

/-- Exact target proposition. The extensions off the parameter domain are immaterial. -/
def Theorem12.{u} : Prop :=
  ∃ φ : ℝ → ℝ, Profile φ ∧ ∀ c : ℝ, 0 ≤ c →
    Both.{u} (fun n ↦ bin n c) (φ c) ∧ Both.{u} (fun n ↦ fixed n c) (φ c)

end LongCycles
