module
public import Canonical
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


variable {x : Fin n} {F Y : Finset (Fin n)} {S T : Finset (Edge n)}

def spokes (x : Fin n) (Y : Finset (Fin n)) := (star x Y.toList).toFinset
def rest (x : Fin n) (S : Finset (Edge n)) := S.filter fun e ↦ x ∉ e.val

theorem no_root (h : T ⊆ rest x S) : ∀ e ∈ (↑T : Graph n), x ∉ e.val :=
  fun _ he ↦ (Finset.mem_filter.mp (h he)).2

theorem spokes_card (nx : x ∉ Y) : (spokes x Y).card = Y.card := by
  symm
  apply Finset.card_bij (fun y h ↦ link x y (fun a ↦ nx (a.symm ▸ h)))
  · intro y h
    simpa [spokes,mem_star] using h
  · intro y _ z _ he
    have e := congrArg Subtype.val he
    simp [link] at e
    rcases e with rfl|⟨rfl,rfl⟩ <;> rfl
  · intro e he
    obtain ⟨y,hy,eq⟩ := Set.mem_toFinset.mp he
    exact ⟨y,Finset.mem_toList.mp hy,Subtype.ext eq.symm⟩

theorem rest_le (x : Fin n) (S : Finset (Edge n)) : S.card ≤ (rest x S).card + n := by
  let Y := Finset.univ.erase x
  have h : S ⊆ rest x S ∪ spokes x Y := by
    intro e he
    apply Finset.mem_union.mpr
    by_cases hx : x ∈ e.val
    · right
      apply Set.mem_toFinset.mpr
      rw [endpoints,Sym2.mem_iff] at hx
      rcases hx with rfl|rfl
      · exact ⟨v e,by simp [Y,(diff e).symm],endpoints e⟩
      · exact ⟨u e,by simp [Y,diff e],(endpoints e).trans (Sym2.eq_swap ..)⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨he,hx⟩)
  apply (Finset.card_le_card h).trans
  apply (Finset.card_union_le ..).trans
  rw [spokes_card (by simp [Y])]
  exact Nat.add_le_add_left (by simpa using Finset.card_le_univ Y) _

def join (x : Fin n) (a : Finset (Fin n) × Finset (Edge n)) := spokes x a.1 ∪ a.2
theorem join_coe (x : Fin n) (a : Finset (Fin n) × Finset (Edge n)) :
    (↑(join x a) : Graph n) = star x a.1.toList ∪ ↑a.2 := by simp [join,spokes]

theorem join_card (nx : x ∉ Y) (h : T ⊆ rest x S) :
    (join x (Y,T)).card = Y.card + T.card := by
  have ds : Disjoint (spokes x Y) T := Finset.disjoint_left.mpr fun e he ht ↦
    no_root h e ht (star_in (Set.mem_toFinset.mp he))
  exact (Finset.card_union_of_disjoint ds).trans (by rw [spokes_card nx])

def coins (q : I) (m d : ℕ) := (q:ℝ)^d*(1-(q:ℝ))^(m-d)
theorem coins_nn (q : I) (m d : ℕ) : 0 ≤ coins q m d :=
  mul_nonneg (pow_nonneg q.property.1 _) (pow_nonneg (sub_nonneg.mpr q.property.2) _)

theorem coins_bound (q : I) (d : ℕ) (h : T ⊆ rest x S) :
    ((q:ℝ)^d*(1-(q:ℝ))^n)*coins q (rest x S).card T.card ≤ coins q S.card (d+T.card) := by
  have hle := rest_le x S
  have ht := Finset.card_le_card h
  unfold coins
  rw [mul_mul_mul_comm,← pow_add,← pow_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg q.property.1 _)
  exact pow_le_pow_of_le_one (sub_nonneg.mpr q.property.2)
    (sub_le_self _ q.property.1) (by omega)


def rateN (q : I) (n k d : ℕ) := ((n-k).choose d:ℝ)*((q:ℝ)^d*(1-(q:ℝ))^n)

theorem exposure (q : I) (k d : ℕ) (nx : x ∉ F) (large : n-k ≤ F.card)
    (hs : spokes x F ⊆ S) (f : Graph n → ℝ) (hf : ∀ G, 0 ≤ f G)
    (a : ℝ) (ha : 0 ≤ a)
    (step : ∀ Y ∈ F.powersetCard d,
        a ≤ avg q (rest x S) (fun G ↦ f (star x Y.toList ∪ G))) :
    rateN q n k d * a ≤ avg q S f := by
  let b := (q:ℝ)^d*(1-(q:ℝ))^n
  have bp : 0 ≤ b := mul_nonneg (pow_nonneg q.property.1 _)
    (pow_nonneg (sub_nonneg.mpr q.property.2) _)
  let U := F.powersetCard d
  let R := (rest x S).powerset
  have m {Y : Finset (Fin n)} (hy : Y ∈ U) := Finset.mem_powersetCard.mp hy
  have r {T : Finset (Edge n)} (ht : T ∈ R) := Finset.mem_powerset.mp ht
  have no {Y} (hy : Y ∈ U) : x ∉ Y := fun h ↦ nx ((m hy).1 h)
  have inj : Set.InjOn (join x) ↑(U ×ˢ R) := by
    rintro ⟨Y,T⟩ h ⟨Z,W⟩ h' e
    obtain ⟨hy,ht⟩ := Finset.mem_product.mp h
    obtain ⟨hz,hw⟩ := Finset.mem_product.mp h'
    have eq := congrArg (fun A : Finset (Edge n) ↦ (↑A : Graph n)) e
    simp only [join_coe] at eq
    obtain ⟨e1,e2⟩ := separate (no hy) (no hz) (no_root (r ht)) (no_root (r hw)) eq
    exact Prod.ext e1 (Finset.coe_injective e2)
  have sub : (U ×ˢ R).image (join x) ⊆ S.powerset := by
    intro A h
    obtain ⟨⟨Y,T⟩,hh,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy,ht⟩ := Finset.mem_product.mp hh
    apply Finset.mem_powerset.mpr
    apply Finset.union_subset _ ((r ht).trans (Finset.filter_subset _ _))
    intro e he
    obtain ⟨y,hy',eq⟩ := Set.mem_toFinset.mp he
    exact hs (Set.mem_toFinset.mpr ⟨y,Finset.mem_toList.mpr
      ((m hy).1 (Finset.mem_toList.mp hy')),eq⟩)
  calc
    _ ≤ ∑ _ ∈ U, b*a := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ ha
      apply mul_le_mul_of_nonneg_right _ bp
      rw [show U.card = F.card.choose d from Finset.card_powersetCard ..]
      exact_mod_cast Nat.choose_le_choose d large
    _ ≤ ∑ z ∈ U ×ˢ R, b*coins q (rest x S).card z.2.card*f (join x z) := by
      rw [Finset.sum_product]
      apply Finset.sum_le_sum
      intro Y hy
      have h := mul_le_mul_of_nonneg_left (step Y hy) bp
      rw [avg_sum,Finset.mul_sum] at h
      simpa only [R,join_coe,coins,mul_assoc] using h
    _ ≤ _ := by
      rw [avg_sum]
      apply Finset.sum_le_sum_of_injOn (join x) inj sub
      · rintro ⟨Y,T⟩ h
        obtain ⟨hy,ht⟩ := Finset.mem_product.mp h
        apply mul_le_mul_of_nonneg_right _ (hf _)
        rw [join_card (no hy) (r ht),(m hy).2]
        exact coins_bound q d (r ht)
      · intro T _ _
        exact mul_nonneg (coins_nn q _ _) (hf _)
end Local
end LongCycles
