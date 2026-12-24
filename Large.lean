module
public import Small
public import DirectedCycle
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

open ErdosAudit

variable {n r : ℕ}

theorem dfs_lower (G : Graph n) (hr : 1 ≤ r) (hn : 4*r < n)
    (h : Crossing (adj G) r) : n-4*r+3 ≤ L G := by
  have H := directedCycle h hr (by simpa using hn)
  rw [Fintype.card_fin] at H
  obtain ⟨Q,nd,path,sz,hp,back⟩ := H
  let v : Fin Q.length ↪ Fin n := ⟨Q.get, List.nodup_iff_injective_get.mp nd⟩
  have hv : Cycle G v := by
    refine ⟨fun i hi ↦ path.getElem i hi, by omega, back⟩
  have qn : Q.length ≤ n := by
    simpa using Fintype.card_le_of_injective v v.injective
  exact sz.trans (best_ge (q := fun k ↦ ∃ w : Fin k ↪ Fin n, Cycle G w) qn ⟨v,hv⟩)

theorem missing_prob {α : Type} [Fintype α] (S : Finset α) (p : I) :
    (setBer((Set.univ : Set α), p)).real {G | ∀ e ∈ S, e ∉ G} =
      (1-(p:ℝ))^S.card := by
  classical
  rw [measureReal_def, setBernoulli_apply']
  have e : ((fun f : α → Prop ↦ {i | f i}) ⁻¹' {G | ∀ a ∈ S, a ∉ G}) =
      (S : Set α).pi (fun _ ↦ ({False} : Set Prop)) := by
    ext f
    simp [Set.mem_pi]
  rw [e, Measure.infinitePi_pi _ (by intros; exact measurableSet_singleton _)]
  simp [bernoulliMeasure_def]

def gapEvent (r : ℕ) (AB : Finset (Fin n) × Finset (Fin n)) : Set (Graph n) :=
  {G | AB.1.card = r ∧ AB.2.card = r ∧ Disjoint AB.1 AB.2 ∧
    ∀ x ∈ AB.1, ∀ y ∈ AB.2, ¬adj G x y}

theorem gap_prob (c : ℝ) (r : ℕ) (AB : Finset (Fin n) × Finset (Fin n)) :
    (bin n c).real (gapEvent r AB) ≤ (1-(density n c:ℝ))^(r*r) := by
  classical
  rcases AB with ⟨A,B⟩
  by_cases h : (gapEvent r (A,B)).Nonempty
  · obtain ⟨G, ha, hb, dis, _⟩ := h
    change A.card = r at ha
    change B.card = r at hb
    change Disjoint A B at dis
    have sep (x : A) (y : B) : x.val ≠ y.val := fun hxy ↦
      Finset.disjoint_left.mp dis x.property (hxy.symm ▸ y.property)
    let f : (↥A × ↥B) → Edge n := fun z ↦
      ⟨s(z.1.val,z.2.val), by simpa using sep z.1 z.2⟩
    have inj : Function.Injective f := by
      rintro ⟨x,y⟩ ⟨a,b⟩ hxy
      have hv := congrArg Subtype.val hxy
      simp only [f, Sym2.eq_iff] at hv
      rcases hv with h | h
      · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
      · exact (sep x b h.1).elim
    let S := Finset.univ.image f
    have hs : S.card = r*r := by
      unfold S
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_coe, ha, hb]
    rw [← hs, ← missing_prob S]
    refine measureReal_mono ?_
    rintro J ⟨_,_,_,nog⟩ e he hmem
    obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_image.mp he
    exact nog x.val x.property y.val y.property ⟨_,hmem,rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty]
    exact pow_nonneg (sub_nonneg.mpr (density n c).property.2) _

theorem fail_prob (n r : ℕ) (c : ℝ) :
    (bin n c).real {G | ¬ Crossing (adj G) r} ≤
      (4:ℝ)^n * (1-(density n c:ℝ))^(r*r) := by
  classical
  have sub : {G : Graph n | ¬ Crossing (adj G) r} ⊆
      ⋃ AB : Finset (Fin n) × Finset (Fin n), gapEvent r AB := by
    intro G hg
    change ¬ Crossing (adj G) r at hg
    unfold Crossing at hg
    push Not at hg
    obtain ⟨A,B,ha,hb,dis,h⟩ := hg
    exact Set.mem_iUnion.mpr ⟨(A,B),ha,hb,dis,h⟩
  apply le_trans (measureReal_mono sub)
  apply le_trans (measureReal_iUnion_fintype_le _)
  apply le_trans (Finset.sum_le_sum fun AB _ ↦ gap_prob c r AB)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num



theorem no_gap_high_degree {c t : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (hct : 5 < c*t^2) :
    ∀ᶠ n : ℕ in atTop, (bin n c).real {G | ¬ Crossing (adj G) ⌈t*n⌉₊} < 1/2 := by
  filter_upwards [eventually_large c, eventually_large 1] with n hn hn1
  have np : (0:ℝ) < n := by linarith
  let r := ⌈t*n⌉₊
  have hr : t*n ≤ (r:ℝ) := Nat.le_ceil _
  apply lt_of_le_of_lt (fail_prob n r c)
  rw [density_val hc hn]
  have a : (4:ℝ)^n ≤ exp ((n:ℝ)*4) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 4]) _
  have b : (1-c/n)^(r*r) ≤ exp ((r:ℝ)*r * (-(c/n))) := by
    rw [← Nat.cast_mul, exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one np).mpr hn.le))
      (by linarith [add_one_le_exp (-(c/n))]) _
  have e := mul_le_mul a b
    (pow_nonneg (sub_nonneg.mpr ((div_le_one np).mpr hn.le)) _) (exp_pos _).le
  apply e.trans_lt
  rw [← exp_add]
  apply lt_of_le_of_lt (b := exp (-(n:ℝ)))
  · apply exp_le_exp.mpr
    have aux : (t*n) * (t*n) * c ≤ (r:ℝ)*r*c := by gcongr
    have hh := mul_lt_mul_of_pos_right hct (sq_pos_of_pos np)
    field_simp
    linarith
  · rw [exp_neg, inv_eq_one_div, div_lt_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp n]

theorem small_probability {ν : ∀ n, Measure (Graph n)} {E : ∀ n, Set (Graph n)}
    (h : Summable fun n : ℕ ↦ ((n.choose 2:ℝ)+1)*(ν n).real (E n)) :
    ∀ᶠ n : ℕ in atTop, (ν n).real (E n) < 1/2 := by
  filter_upwards [h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with n hn
  exact lt_of_le_of_lt (le_mul_of_one_le_left measureReal_nonneg (by simp)) hn

theorem avoid {μ : Measure (Graph n)} [IsProbabilityMeasure μ] {S T : Set (Graph n)}
    (h : μ.real S < 1/2) (k : μ.real T < 1/2) : ∃ G, G ∉ S ∧ G ∉ T := by
  by_contra! he
  have eq : S ∪ T = Set.univ := Set.eq_univ_of_forall fun G ↦ or_iff_not_imp_left.mpr (he G)
  have u := measureReal_union_le (μ := μ) S T
  rw [eq, probReal_univ] at u
  linarith

theorem TailControl.good {c x ε : ℝ} (h : TailControl c x) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (bin n c).real (Bad n x ε) < 1/2 :=
  small_probability (ν := fun n ↦ bin n c) (E := fun n ↦ Bad n x ε) (h ε he)

theorem close_both {G : Graph n} {x ε : ℝ} (h : G ∉ Bad n x ε) :
    |(L G:ℝ)/n-x| < ε ∧ |(P G:ℝ)/n-x| < ε := by
  have hd : dist (obs G) (x,x) < ε := lt_of_not_ge h
  simpa [obs, Prod.dist_eq, Real.dist_eq, max_lt_iff] using hd

theorem TailControl.range {c x : ℝ} (h : TailControl c x) : 0 ≤ x ∧ x ≤ 1 := by
  have aux (ε : ℝ) (he : 0 < ε) : -ε < x ∧ x < 1+ε := by
    obtain ⟨n, hg, hn⟩ := ((h.good he).and (eventually_large 0)).exists
    obtain ⟨G,hG,_⟩ := avoid hg hg
    have hh := abs_lt.mp (close_both hG).2
    have h1 : (P G:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast P_le_n G)
    have h0 : 0 ≤ (P G:ℝ)/n := by positivity
    constructor <;> linarith
  constructor
  · by_contra! e
    linarith [(aux (-x) (by linarith)).1]
  · by_contra! e
    linarith [(aux (x-1) (by linarith)).2]

theorem TailControl.near {c x ε : ℝ} (h : TailControl c x) (hc : 0 ≤ c)
    (he : 0 < ε) (he1 : ε ≤ 1) (hc' : c ≤ 1 + ε^2/8) : x < 2*ε := by
  have a := small_probability (ν := fun n ↦ bin n c) (E := fun n ↦ Bad n 0 ε)
    (near_threshold hc he he1 hc')
  obtain ⟨n,hn,hn'⟩ := ((h.good he).and a).exists
  obtain ⟨G,hG,hG'⟩ := avoid hn hn'
  linarith [(abs_lt.mp (close_both hG).1).1, (abs_lt.mp (close_both hG').1).2]

theorem TailControl.large {c x t : ℝ} (h : TailControl c x)
    (ht : 0 < t) (ht' : t < 1/8) (hc : 0 ≤ c) (hct : 5 < c*t^2) : 1-6*t < x := by
  obtain ⟨n,hn,hn',hn0⟩ := ((h.good ht).and ((no_gap_high_degree ht hc hct).and
    (eventually_large (4/t)))).exists
  obtain ⟨G,hG,hgap⟩ := avoid hn hn'
  have np : (0:ℝ) < n := lt_trans (by positivity) hn0
  have cr : Crossing (adj G) ⌈t*n⌉₊ := not_not.mp hgap
  have tn : 4 < t*n := by rw [mul_comm]; exact (div_lt_iff₀ ht).mp hn0
  have up := Nat.ceil_lt_add_one (show 0 ≤ t*n by positivity)
  have hr : 1 ≤ ⌈t*n⌉₊ := Nat.lt_ceil.mpr (by simp; linarith)
  have hr' : 4 * ⌈t*n⌉₊ < n := by
    have hh : 4 * (⌈t*n⌉₊:ℝ) < n := by nlinarith
    exact_mod_cast hh
  have hh := dfs_lower G hr hr' cr
  have hl : (n:ℝ) + 3 ≤ L G + 4 * (⌈t*n⌉₊:ℝ) := by
    exact_mod_cast (show n + 3 ≤ L G + 4 * ⌈t*n⌉₊ by omega)
  have hb : 1-5*t ≤ (L G:ℝ)/n := (le_div_iff₀ np).mpr (by linarith)
  linarith [(abs_lt.mp (close_both hG).1).2]

end LongCycles
