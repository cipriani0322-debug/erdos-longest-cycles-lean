module
public import Statement
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

variable {n k : ℕ}

theorem subset_prob {α : Type} [Fintype α] (S : Finset α) (p : I) :
    (setBer((Set.univ : Set α), p)).real {G | (S : Set α) ⊆ G} = (p:ℝ)^S.card := by
  classical
  rw [measureReal_def, setBernoulli_apply']
  have e : ((fun f : α → Prop ↦ {i | f i}) ⁻¹' {G | (S : Set α) ⊆ G}) =
      (S : Set α).pi (fun _ ↦ ({True} : Set Prop)) := by
    ext f
    simp [Set.mem_pi, Set.subset_def]
  rw [e, Measure.infinitePi_pi _ (by intros; exact measurableSet_singleton _)]
  simp [bernoulliMeasure_def]

def link (v : Fin k ↪ Fin n) (i : Fin (k-1)) : Edge n :=
  ⟨s(v ⟨i.val, by omega⟩,v ⟨i.val+1, by omega⟩), by
    simp only [Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff, v.injective.eq_iff]
    intro h
    have := congrArg Fin.val h
    simp at this⟩

theorem link_inj (v : Fin k ↪ Fin n) : Function.Injective (link v) := by
  intro i j h
  have e := congrArg Subtype.val h
  simp only [link, Sym2.eq_iff, v.injective.eq_iff, Fin.mk.injEq] at e
  apply Fin.ext
  omega

theorem path_bound (v : Fin k ↪ Fin n) (c : ℝ) :
    (bin n c).real {G | Path G v} ≤ (density n c : ℝ)^(k-1) := by
  classical
  let S := Finset.univ.image (link v)
  have hcard : S.card = k-1 := by
    unfold S
    rw [Finset.card_image_of_injective _ (link_inj v), Finset.card_univ, Fintype.card_fin]
  have h := subset_prob S (density n c)
  rw [hcard] at h
  apply le_trans _ h.le
  refine measureReal_mono ?_
  intro G hg e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a, ha, heq⟩ := hg i.val (by omega)
  have hh : a = link v i := Subtype.ext heq
  exact hh ▸ ha

theorem path_prefix (G : Graph n) (hk : 0 < k) (hp : k ≤ P G) :
    ∃ v : Fin k ↪ Fin n, Path G v := by
  have h : ∃ v : Fin (P G) ↪ Fin n, Path G v :=
    (best_spec n (fun j ↦ ∃ v : Fin j ↪ Fin n, Path G v)).2 (lt_of_lt_of_le hk hp)
  obtain ⟨v,hv⟩ := h
  exact ⟨(Fin.castLEEmb hp).trans v, fun i hi ↦ hv i (by omega)⟩

theorem path_count (n k : ℕ) (hk : 0 < k) (c : ℝ) :
    (bin n c).real {G | k ≤ P G} ≤
      (n.descFactorial k : ℝ) * (density n c : ℝ)^(k-1) := by
  classical
  let A := fun v : Fin k ↪ Fin n ↦ {G | Path G v}
  have he : {G : Graph n | k ≤ P G} ⊆ ⋃ v, A v := by
    intro G hG
    exact Set.mem_iUnion.mpr (path_prefix G hk hG)
  apply le_trans (measureReal_mono he)
  apply le_trans (measureReal_iUnion_fintype_le A)
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k ↪ Fin n)))
    (fun v _ ↦ path_bound v c)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul] at hh
  exact hh


theorem falling {n k : ℕ} (hn : (0:ℝ) < n) (hk : k ≤ n) :
    (n.descFactorial k : ℝ) ≤ (n:ℝ)^k * exp (-(k:ℝ)*(k-1)/(2*n)) := by
  have sm : (∑ i ∈ Finset.range k, (i:ℝ)) * 2 = (k:ℝ) * (k-1) := by
    cases k with
    | zero => simp
    | succ k =>
      have a := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two (k+1))
      rw [Nat.add_sub_cancel] at a
      push_cast at *
      simpa using a
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  calc
    _ ≤ ∏ i ∈ Finset.range k, ((n:ℝ) * exp (-(i:ℝ)/n)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) ?_
      intro i hi
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hn.le)
      field_simp
      linarith
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
      congr 2
      field_simp
      linarith

theorem longPath {n k : ℕ} {c ε : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 + ε^2/8)
    (he : 0 < ε) (hn : c < n) (hk : k ≤ n) (hlarge : 2 ≤ ε*n) (hkn : ε*n ≤ k) :
    (bin n c).real {G | k ≤ P G} ≤ n * exp (-(ε^2/8)*n) := by
  have np : (0:ℝ) < n := hc.trans_lt hn
  have kp : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have kn : (k:ℝ) ≤ n := by exact_mod_cast hk
  apply (path_count n k kp c).trans
  rw [density_val hc hn]
  apply (mul_le_mul_of_nonneg_right (falling np hk) (by positivity : 0 ≤ (c/n)^(k-1))).trans
  have e : c ≤ exp (ε^2/8) := by linarith [add_one_le_exp (ε^2/8)]
  rw [div_pow]
  calc
    _ = n * (exp (-(k:ℝ)*(k-1)/(2*n)) * c^(k-1)) := by
      rw [show (n:ℝ)^k = (n:ℝ)^(k-1)*n by rw [← pow_succ, Nat.sub_add_cancel kp]]
      field_simp
    _ ≤ n * (exp (-(k:ℝ)*(k-1)/(2*n)) * exp (ε^2/8)^(k-1)) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← exp_add, Nat.cast_sub kp, Nat.cast_one]
      apply mul_le_mul_of_nonneg_left _ np.le
      apply exp_le_exp.mpr
      have aux : (ε*n) * (ε*n/2) ≤ (k:ℝ) * (k-1) :=
        mul_le_mul hkn (by linarith) (by positivity) (by positivity)
      have sq : (k-1:ℝ) * (ε^2/8) ≤ n * (ε^2/8) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have g : -(k:ℝ)*(k-1)/(2*n) ≤ -(ε^2/4)*n := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith

end LongCycles
