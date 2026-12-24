module
public import Interpolation
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

open scoped Classical
variable {n : ℕ}

def missing (S : Finset (Edge n)) : Set (Graph n) := {G | ∀ e ∈ S, e ∉ G}
def config (S T : Finset (Edge n)) : Set (Graph n) :=
  {G | G ∈ missing S ∧ ∀ e ∈ T, e ∈ G}

theorem avoidance_unique (μ ν : Measure (Graph n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ S, μ.real (missing S) = ν.real (missing S)) : μ = ν := by
  have all (T S : Finset (Edge n)) : μ.real (config S T) = ν.real (config S T) := by
    induction T using Finset.induction_on generalizing S with
    | empty => simpa [config] using h S
    | @insert a T ha ih =>
      have eq : config S (insert a T) = config S T \ config (insert a S) T := by
        ext G
        simp only [config, missing, Set.mem_ofPred_eq, Set.mem_sdiff,
          Finset.forall_mem_insert]
        tauto
      have sub : config (insert a S) T ⊆ config S T := by
        intro G hg
        exact ⟨fun e he ↦ hg.1 e (Finset.mem_insert_of_mem he),hg.2⟩
      rw [eq, measureReal_sdiff sub (Set.toFinite _).measurableSet,
        measureReal_sdiff sub (Set.toFinite _).measurableSet, ih, ih]
  apply Measure.ext_of_singleton
  intro G
  have eq : config (Gᶜ).toFinset G.toFinset = {G} := by
    ext H
    simp only [config, missing, Set.mem_ofPred_eq, Set.mem_toFinset,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a,b⟩
      exact Set.Subset.antisymm (fun x hx ↦ Classical.byContradiction fun h ↦ a x h hx) (fun x hx ↦ b x hx)
    · rintro rfl
      exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  have hh := all G.toFinset (Gᶜ).toFinset
  rw [eq, measureReal_def, measureReal_def] at hh
  exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp hh


def second (n : ℕ) (a b : ℝ) : Measure (Graph n) := bin n ((b-a)*n/(n-a))

instance (n : ℕ) (a b : ℝ) : IsProbabilityMeasure (second n a b) := by
  unfold second
  infer_instance

theorem second_density {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hn : b < n) :
    (density n ((b-a)*n/(n-a)):ℝ) = (b-a)/(n-a) := by
  have np : (0:ℝ) < n := by linarith
  have ap : 0 < (n:ℝ)-a := by linarith
  have bp := sub_pos.mpr hab
  have h : (b-a)*n/(n-a) < n := (div_lt_iff₀ ap).mpr (by nlinarith)
  rw [density_val (by positivity) h]
  field_simp

def joinGraph (z : Graph n × Graph n) : Graph n := z.1 ∪ z.2

theorem sprinkle {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hn : b < n) :
    ((bin n a).prod (second n a b)).map joinGraph = bin n b := by
  have ms : Measurable (@joinGraph n) := measurable_of_countable _
  let μ := (bin n a).prod (second n a b)
  have prob : IsProbabilityMeasure (μ.map joinGraph) :=
    ⟨by rw [Measure.map_apply ms MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply avoidance_unique (μ.map joinGraph) (bin n b)
  intro S
  have eq : joinGraph ⁻¹' missing S = missing S ×ˢ missing S := by
    ext z
    simp only [missing, Set.mem_preimage, joinGraph, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_prod, not_or, forall_and]
  rw [map_measureReal_apply ms (Set.toFinite _).measurableSet,eq]
  unfold μ
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]
  unfold second bin missing
  rw [missing_prob, missing_prob, missing_prob, density_val ha (hab.trans hn),
    second_density ha hab hn, density_val (ha.trans hab.le) hn, ← mul_pow]
  have np : (0:ℝ) < n := by linarith
  have ap : 0 < (n:ℝ)-a := by linarith
  congr 1
  field_simp
  ring

theorem conditional_failure {a b d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hn : b < n)
    (hd : 0 ≤ d) (S T : Set (Graph n))
    (h : ∀ G ∉ S, (second n a b).real {J | G ∪ J ∈ T} ≤ d) :
    (bin n b).real T ≤ (bin n a).real S + d := by
  let Y := (joinGraph ⁻¹' T).indicator (1 : Graph n × Graph n → ℝ)
  have eq (G : Graph n) :
      (∫ J, Y (G,J) ∂second n a b) = (second n a b).real {J | G ∪ J ∈ T} := by
    rw [← integral_indicator_one (Set.toFinite _).measurableSet]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro J
    simp [Y,Set.indicator,joinGraph]
  have ms : Measurable (@joinGraph n) := measurable_of_countable _
  rw [← sprinkle ha hab hn, map_measureReal_apply ms (Set.toFinite _).measurableSet,
    ← integral_indicator_one (Set.toFinite _).measurableSet,
    integral_prod Y Integrable.of_finite]
  calc
    _ ≤ ∫ G, S.indicator (1 : Graph n → ℝ) G + d ∂bin n a := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro G
      simp only [eq]
      by_cases hg : G ∈ S
      · rw [Set.indicator_of_mem hg, Pi.one_apply]
        exact measureReal_le_one.trans (by linarith)
      · rw [Set.indicator_of_notMem hg, zero_add]
        exact h G hg
    _ = _ := by
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_indicator_one (Set.toFinite _).measurableSet,integral_const,
        probReal_univ,one_smul]

end LongCycles
