module
public import Thermal
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

namespace Marks
open ErdosAudit
variable {d : ℕ} {A B : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

abbrev iid (μ : Measure ℝ) (d : ℕ) := Measure.pi (fun _ : Fin d ↦ μ)
def noneIn (B : Set ℝ) (d : ℕ) := {x : Fin d → ℝ | ∀ i, x i ∉ B}
def hit (A B : Set ℝ) (i : Fin d) :=
  {x : Fin d → ℝ | x i ∈ A ∧ ∀ k, k ≠ i → x k ∉ B}
def single (A B : Set ℝ) (d : ℕ) := ⋃ i : Fin d, hit A B i
def few (B : Set ℝ) (d : ℕ) :=
  {x : Fin d → ℝ | ∀ i j, x i ∈ B → x j ∈ B → i = j}

theorem none_meas (hB : MeasurableSet B) (d : ℕ) : MeasurableSet (noneIn B d) := by
  simp only [noneIn, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ hB.compl.preimage (show Measurable (fun x : Fin d → ℝ ↦ x i) from measurable_pi_apply i)

theorem hit_meas (hA : MeasurableSet A) (hB : MeasurableSet B) (i : Fin d) :
    MeasurableSet (hit A B i) := by
  simp only [hit, Set.ofPred_and, Set.ofPred_forall]
  exact (hA.preimage (show Measurable (fun x : Fin d → ℝ ↦ x i) from measurable_pi_apply i)).inter (MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦ hB.compl.preimage (show Measurable (fun x : Fin d → ℝ ↦ x k) from measurable_pi_apply k))

theorem none_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (hB : MeasurableSet B) (d : ℕ) :
    (iid μ d).real (noneIn B d) = (1-μ.real B)^d := by
  have eq : noneIn B d = Set.univ.pi (fun _ : Fin d ↦ Bᶜ) := by
    ext x
    simp [noneIn,Set.mem_pi]
  rw [eq,measureReal_def,Measure.pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,
    ← measureReal_def,measureReal_compl hB,probReal_univ]

theorem hit_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (hB : MeasurableSet B) (i : Fin d) :
    (iid μ d).real (hit A B i) = (1-μ.real B)^(d-1)*μ.real A := by
  let S := fun k : Fin d ↦ if k = i then A else Bᶜ
  have eq : hit A B i = Set.univ.pi S := by
    ext x
    simp only [hit,Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,forall_true_left]
    constructor
    · rintro ⟨ha,hb⟩ k
      by_cases e : k = i
      · simpa [S,e] using ha
      · simpa [S,e] using hb k e
    · intro h
      exact ⟨by simpa [S] using h i,fun k hk ↦ by simpa [S,hk] using h k⟩
  rw [eq,measureReal_def,Measure.pi_pi,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have e : (∏ k ∈ Finset.univ.erase i, μ (S k)) = ∏ _k ∈ Finset.univ.erase i, μ Bᶜ :=
    Finset.prod_congr rfl fun k hk ↦ by rw [show S k = Bᶜ by simp [S,(Finset.mem_erase.mp hk).1]]
  rw [e,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
    Fintype.card_fin,ENNReal.toReal_mul,ENNReal.toReal_pow,← measureReal_def,
    measureReal_compl hB,probReal_univ,show S i = A by simp [S]]
  rfl

theorem single_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (hB : MeasurableSet B) (sub : A ⊆ B) (d : ℕ) :
    (iid μ d).real (single A B d) = d*((1-μ.real B)^(d-1)*μ.real A) := by
  have pair : Pairwise (Function.onFun Disjoint (fun i : Fin d ↦ hit A B i)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj ↦ hj.2 i hij (sub hi.1)
  rw [single,measureReal_iUnion_fintype pair (hit_meas hA hB)]
  simp [hit_prob μ hB]

theorem few_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (hB : MeasurableSet B) (d : ℕ) :
    (iid μ d).real (few B d) = (iid μ d).real (noneIn B d) + (iid μ d).real (single B B d) := by
  have e : few B d = noneIn B d ∪ single B B d := by
    ext x
    constructor
    · intro h
      by_cases hh : ∃ i, x i ∈ B
      · obtain ⟨i,hi⟩ := hh
        exact Or.inr (Set.mem_iUnion.mpr ⟨i,hi,fun j hj he ↦ hj (h j i he hi)⟩)
      · exact Or.inl (fun i hi ↦ hh ⟨i,hi⟩)
    · rintro (h|h) i j hi hj
      · exact (h i hi).elim
      · obtain ⟨k,_,hk⟩ := Set.mem_iUnion.mp h
        exact (Classical.byContradiction fun he ↦ hk i he hi : i = k).trans
          (Classical.byContradiction fun he ↦ hk j he hj : j = k).symm
  rw [e]
  apply measureReal_union _ (MeasurableSet.iUnion (hit_meas hB hB))
  apply Set.disjoint_left.mpr
  intro x hx h
  obtain ⟨i,hi,_⟩ := Set.mem_iUnion.mp h
  exact hx i hi

def wt (c : ℝ) (d : ℕ) := exp (-c) * (c^d / d.factorial)

theorem sum_none (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) (hB : MeasurableSet B) :
    HasSum (fun d ↦ wt c d * (iid μ d).real (noneIn B d)) (exp (-(c*μ.real B))) := by
  have e := (NormedSpace.expSeries_div_hasSum_exp (c*(1-μ.real B))).mul_left (exp (-c))
  rw [← Real.exp_eq_exp_ℝ,← exp_add,show -c+c*(1-μ.real B)= -(c*μ.real B) by ring] at e
  apply e.congr_fun
  intro d
  rw [none_prob μ hB,wt,mul_pow]
  ring

theorem sum_single (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (sub : A ⊆ B) :
    HasSum (fun d ↦ wt c d * (iid μ d).real (single A B d)) (c*μ.real A*exp (-(c*μ.real B))) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,single_prob μ hA hB sub,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
  apply ((sum_none μ c hB).mul_left (c*μ.real A)).congr_fun
  intro d
  rw [none_prob μ hB,wt,wt,Nat.factorial_succ,pow_succ,Nat.add_sub_cancel]
  push_cast
  field_simp

theorem sum_few (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) (hB : MeasurableSet B) :
    HasSum (fun d ↦ wt c d * (iid μ d).real (few B d)) (q (c*μ.real B)) := by
  have e := (sum_none μ c hB).add (sum_single μ c hB hB (Set.Subset.refl B))
  simp only [few_prob μ hB,mul_add,q,add_mul,one_mul]
  exact e

end Marks
end LongCycles
