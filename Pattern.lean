module
public import Explore
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


variable {r : ℕ}
@[ext] structure Pattern (r : ℕ) where
  val : Tree
  level : depth val r

namespace Pattern
def leaf : Pattern 0 := ⟨.tip,by simp [depth]⟩

theorem only_leaf (t : Pattern 0) : t = leaf := by
  rcases t with ⟨_|⟨d,b⟩,h⟩
  · rfl
  · simp [depth] at h

def node (d : ℕ) (b : Fin d → Pattern r) : Pattern (r+1) :=
  ⟨.grow d (fun i ↦ (b i).val),by simpa [depth] using fun i ↦ (b i).level⟩

theorem onto (t : Pattern (r+1)) : ∃ (d : ℕ) (b : Fin d → Pattern r), node d b = t := by
  rcases t with ⟨_|⟨d,b⟩,h⟩
  · simp [depth] at h
  · rw [depth] at h
    exact ⟨d,fun i ↦ ⟨b i,h.2 i⟩,rfl⟩

theorem node_deg {d' : ℕ} {b : Fin d → Pattern r} {b' : Fin d' → Pattern r}
    (e : node d b = node d' b') : d = d' :=
  (Tree.grow.inj (congrArg val e)).1

theorem node_inj (r d : ℕ) : Function.Injective (@node r d) := by
  intro b b' e
  have h : (fun i ↦ (b i).val) = (fun i ↦ (b' i).val) :=
    eq_of_heq (Tree.grow.inj (congrArg val e)).2
  exact funext fun i ↦ Pattern.ext (congrFun h i)

instance instCountable (r : ℕ) : Countable (Pattern r) := by
  induction r with
  | zero =>
    exact Function.Surjective.countable (f := fun _ : Unit ↦ leaf)
      fun t ↦ ⟨(),(only_leaf t).symm⟩
  | succ r ih =>
    let f : (Σ d, Fin d → Pattern r) → Pattern (r+1) := fun z ↦ node z.1 z.2
    apply Function.Surjective.countable (f := f)
    intro t
    obtain ⟨d,b,e⟩ := onto t
    exact ⟨⟨d,b⟩,e⟩

instance : MeasurableSpace (Pattern r) := ⊤
instance : MeasurableSingletonClass (Pattern r) := ⟨fun _ ↦ trivial⟩
end Pattern


section
variable {α : Type} [MeasurableSpace α]
def blend (hc : 0 ≤ c) (ν : ℕ → ProbabilityMeasure α) : ProbabilityMeasure α :=
  ⟨Measure.sum fun d ↦ ENNReal.ofReal (wt c d) • (ν d : Measure α), by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (wt_nn hc) (poisson_sum c).summable,
      (poisson_sum c).tsum_eq,ENNReal.ofReal_one]⟩

theorem blend_mix (hc : 0 ≤ c) (ν : ℕ → ProbabilityMeasure α)
    {f : α → ℝ} (hm : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Mix c (fun d ↦ ∫ x, f x ∂(ν d : Measure α)) (∫ x, f x ∂(blend hc ν : Measure α)) := by
  have h := integrable_unit (μ := (blend hc ν : Measure α)) hm hf
  change Integrable f (Measure.sum fun d ↦ ENNReal.ofReal (wt c d) • (ν d : Measure α)) at h
  have z := hasSum_integral_measure h
  simp only [integral_smul_measure,ENNReal.toReal_ofReal (wt_nn hc _),smul_eq_mul] at z
  exact z
end

def brood (μ : ProbabilityMeasure (Pattern r)) (d : ℕ) :=
  (ProbabilityMeasure.pi (fun _ : Fin d ↦ μ)).map (@Pattern.node r d)

def pgw (hc : 0 ≤ c) : (r : ℕ) → ProbabilityMeasure (Pattern r)
  | 0 => ⟨Measure.dirac Pattern.leaf,inferInstance⟩
  | r+1 => blend hc (brood (pgw hc r))
end Local
end LongCycles
