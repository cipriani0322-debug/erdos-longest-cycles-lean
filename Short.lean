module
public import Frontier
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

open scoped Classical
variable {n k T : ℕ} {G : Graph n}

theorem cycle_prob (v : Fin k ↪ Fin n) (hk : 3 ≤ k) (c : ℝ) :
    (bin n c).real {G | Cycle G v} ≤ (density n c:ℝ)^k := by
  let a : Fin k := ⟨k-1, by omega⟩
  let b : Fin k := ⟨0, by omega⟩
  let e : Edge n := ⟨s(v a, v b), by
    simp only [Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff, v.injective.eq_iff]
    intro he
    have h := congrArg Fin.val he
    change k-1 = 0 at h
    omega⟩
  let S := Finset.univ.image (link v)
  have hne : e ∉ S := by
    intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have eq := congrArg Subtype.val hi
    simp only [link,e,a,b,Sym2.eq_iff,v.injective.eq_iff,Fin.mk.injEq] at eq
    omega
  have hcard : (insert e S).card = k := by
    rw [Finset.card_insert_of_notMem hne]
    unfold S
    rw [Finset.card_image_of_injective _ (link_inj v),Finset.card_univ,Fintype.card_fin]
    omega
  have h := subset_prob (insert e S) (density n c)
  rw [hcard] at h
  apply le_trans _ h.le
  refine measureReal_mono ?_
  rintro G ⟨hp,_,x,hx,eq⟩ z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · have he : x = e := Subtype.ext eq
    exact he ▸ hx
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,hy'⟩ := hp i.val (by omega)
    have e' : y = link v i := Subtype.ext hy'
    exact e' ▸ hy

def ShortPack (T : ℕ) (G : Graph n) (S : Finset (Block n)) : Prop :=
  Packing G S ∧ ∀ b ∈ S, b.closed = true ∧ b.len ≤ T

def short (T : ℕ) (G : Graph n) :=
  best n (fun m ↦ ∃ S, ShortPack T G S ∧ (∑ b ∈ S, b.len) = m)

theorem short_le {S : Finset (Block n)} (hs : ShortPack T G S) :
    (∑ b ∈ S, b.len) ≤ short T G :=
  best_ge (q := fun m ↦ ∃ S, ShortPack T G S ∧ (∑ b ∈ S, b.len) = m)
    (packing_bound hs.1) ⟨S,hs,rfl⟩

theorem short_max (T : ℕ) (G : Graph n) :
    ∃ S, ShortPack T G S ∧ (∑ b ∈ S, b.len) = short T G := by
  rcases Nat.eq_zero_or_pos (short T G) with e|h
  · exact ⟨∅, by simp [ShortPack,Packing], by simp [e]⟩
  · exact (best_spec n (fun m ↦ ∃ S, ShortPack T G S ∧ (∑ b ∈ S, b.len) = m)).2 h

theorem short_mono {H : Graph n} (h : G ⊆ H) : short T G ≤ short T H := by
  obtain ⟨S,hs,e⟩ := short_max T G
  rw [← e]
  apply short_le
  refine ⟨⟨?_,hs.1.2⟩,hs.2⟩
  have edge {a b} : adj G a b → adj H a b := by
    rintro ⟨e,he,eq⟩
    exact ⟨e,h he,eq⟩
  intro b hb
  obtain ⟨hl,hv⟩ := hs.1.1 b hb
  refine ⟨hl,?_⟩
  rw [ite_eq_left (hs.2 b hb).1] at hv ⊢
  obtain ⟨hp,hk,hc⟩ := hv
  exact ⟨fun i hi ↦ edge (hp i hi),hk,edge hc⟩

theorem short_change (T n : ℕ) : BoundedChange (fun G : Graph n ↦ (short T G:ℝ)) T := by
  intro e G
  have lo := short_mono (T := T) (Set.subset_insert e G)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr lo)), sub_le_iff_le_add']
  suffices hh : short T (insert e G) ≤ short T G + T by exact_mod_cast hh
  obtain ⟨S,hs,hS⟩ := short_max T (insert e G)
  rw [← hS]
  by_cases h : ∃ b ∈ S, contains b e
  · obtain ⟨b,hb,he⟩ := h
    have h' : ShortPack T G (S.erase b) := by
      refine ⟨⟨?_,?_⟩,fun z hz ↦ hs.2 z (Finset.mem_of_mem_erase hz)⟩
      · intro z hz
        obtain ⟨hne,hz'⟩ := Finset.mem_erase.mp hz
        apply valid_away (hs.1.1 z hz')
        intro hze
        obtain ⟨x,hx⟩ : ∃ x, x ∈ e.val := by
          induction e.val using Sym2.inductionOn with
          | _ x y => exact ⟨x,by simp⟩
        exact Finset.disjoint_left.mp (hs.1.2 hz' hb hne) (hze x hx) (he x hx)
      · intro z hz y hy ne
        exact hs.1.2 (Finset.mem_of_mem_erase hz) (Finset.mem_of_mem_erase hy) ne
    rw [← Finset.sum_erase_add _ _ hb]
    exact Nat.add_le_add (short_le h') (hs.2 b hb).2
  · have h' : ShortPack T G S :=
      ⟨⟨fun b hb ↦ valid_away (hs.1.1 b hb) (fun he ↦ h ⟨b,hb,he⟩),hs.1.2⟩,hs.2⟩
    exact le_trans (short_le h') (Nat.le_add_right ..)


def labelled (G : Graph n) (k : ℕ) :=
  Finset.univ.filter (fun v : Fin k ↪ Fin n ↦ Cycle G v)

theorem short_count (T : ℕ) (G : Graph n) :
    short T G ≤ ∑ k ∈ Finset.Icc 3 T, k * (labelled G k).card := by
  obtain ⟨S,hs,hmax⟩ := short_max T G
  have hv (b : Block n) (hb : b ∈ S) : Cycle G b.vertices := by
    have h := (hs.1.1 b hb).2
    rwa [ite_eq_left (hs.2 b hb).1] at h
  have hlen (b) (hb : b ∈ S) : b.len ∈ Finset.Icc 3 T :=
    Finset.mem_Icc.mpr ⟨(hv b hb).2.choose, (hs.2 b hb).2⟩
  rw [← hmax, ← Finset.sum_fiberwise_of_maps_to hlen Block.len]
  apply Finset.sum_le_sum
  intro j _
  let f := fun v : Fin j ↪ Fin n ↦ (⟨j,v,true⟩ : Block n)
  let U := S.filter fun b ↦ b.len = j
  have sub : U ⊆ (labelled G j).image f := by
    rintro ⟨k,v,c⟩ h
    obtain ⟨hS,hk⟩ := Finset.mem_filter.mp h
    change k = j at hk
    subst k
    have hc : c = true := (hs.2 _ hS).1
    subst c
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv _ hS⟩,rfl⟩
  have hcard := (Finset.card_le_card sub).trans Finset.card_image_le
  have eq : (∑ b ∈ U, b.len) = ∑ _b ∈ U, j :=
    Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.mp hb).2
  rw [eq, Finset.sum_const, smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ hcard

theorem count_mean {c : ℝ} (hc : 0 ≤ c) (hn : c < n) (hk : 3 ≤ k) :
    (∫ G, ((labelled G k).card:ℝ) ∂bin n c) ≤ c^k := by
  let indic := fun v : Fin k ↪ Fin n ↦ {G | Cycle G v}.indicator (1 : Graph n → ℝ)
  have e (G : Graph n) : ((labelled G k).card:ℝ) = ∑ v, indic v G := by
    unfold labelled indic
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : Cycle G v <;> simp [Set.indicator,h]
  simp_rw [e]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have one (v : Fin k ↪ Fin n) : (∫ G, indic v G ∂bin n c) ≤ (density n c:ℝ)^k := by
    unfold indic
    rw [integral_indicator_one (Set.toFinite _).measurableSet]
    exact cycle_prob v hk c
  apply le_trans (Finset.sum_le_sum fun v _ ↦ one v)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, density_val hc hn]
  have np : (0:ℝ) < n := hc.trans_lt hn
  have hh : (n.descFactorial k : ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow n k
  apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (c/n)^k))
  rw [← mul_pow, mul_div_cancel₀ _ np.ne']

theorem short_mean {c : ℝ} (hc : 0 ≤ c) (hn : c < n) (T : ℕ) :
    (∫ G, (short T G:ℝ) ∂bin n c) ≤ ∑ j ∈ Finset.Icc 3 T, (j:ℝ)*c^j := by
  have point (G : Graph n) :
      (short T G:ℝ) ≤ ∑ j ∈ Finset.Icc 3 T, (j:ℝ)*((labelled G j).card:ℝ) := by
    exact_mod_cast short_count T G
  apply le_trans (integral_mono (μ := bin n c) Integrable.of_finite Integrable.of_finite point)
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  apply Finset.sum_le_sum
  intro j hj
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (count_mean hc hn (Finset.mem_Icc.mp hj).1) (by positivity)

/-- Weighted summability for the discarded short cycles, via Lemma 2.3. -/
theorem short_tail {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) (hT : 3 ≤ T) :
    Summable fun n : ℕ ↦ ((n.choose 2:ℝ)+1) *
      (bin n c).real {G | ε*n ≤ (short T G:ℝ)} := by
  have tp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have ep : 0 < ε/2 := by positivity
  obtain ⟨a,ha,h⟩ := concentration hc tp ep
  apply weighted_summable ha (fun n ↦ measureReal_nonneg)
  let C := ∑ j ∈ Finset.Icc 3 T, (j:ℝ)*c^j
  filter_upwards [eventually_large c,eventually_large (C/(ε/2)),eventually_large 2]
    with n hn hn' hn2
  apply le_trans _ (mul_le_mul_of_nonneg_right hn2.le (exp_pos _).le)
  apply le_trans _ (h n hn _ (short_change T n))
  refine measureReal_mono ?_
  intro G hg
  change ε*n ≤ (short T G:ℝ) at hg
  have e : (∫ H, (short T H:ℝ) ∂bin n c) < n*(ε/2) :=
    (short_mean hc hn T).trans_lt ((div_lt_iff₀ ep).mp hn')
  change ε/2*n < |(short T G:ℝ) - ∫ H, (short T H:ℝ) ∂bin n c|
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith

#print axioms short_tail
end LongCycles
