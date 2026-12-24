module
public import Frequency
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Local
open scoped Classical
open Rec Matching Marks
variable {K n j d : ℕ} {p : Param} {c : ℝ}


def hit (ts : List Tree) (V P : VList n) (G : Graph n) : ℝ := if Forest G ts V P then 1 else 0

theorem hit_nn (ts : List Tree) (V P : VList n) (G : Graph n) : 0 ≤ hit ts V P G := by
  unfold hit; split <;> norm_num

structure Fresh (k : ℕ) (F : Finset (Fin n)) (V P : VList n) (S : Finset (Edge n)) : Prop where
  large : n-k ≤ F.card
  nd : (V++P).Nodup
  free : ∀ z ∈ V++P, z ∉ F
  full : ∀ z, z ∈ V ∨ z ∈ F → spokes z F ⊆ S

variable {k : ℕ} {x : Fin n} {F Y : Finset (Fin n)} {V P : VList n} {S : Finset (Edge n)}

theorem Fresh.tip (h : Fresh k F (x::V) P S) : Fresh k F V (x::P) S := by
  refine ⟨h.large,List.perm_middle.nodup_iff.mpr h.nd,?_,?_⟩
  · exact fun z hz ↦ h.free z (List.perm_middle.mem_iff.mp hz)
  · intro z hz
    apply h.full
    simp only [List.mem_cons]; tauto

theorem Fresh.nd_step (h : Fresh k F (x::V) P S) (hy : Y ⊆ F) :
    (x::(Y.toList++(V++P))).Nodup := by
  obtain ⟨nx,hv⟩ := List.nodup_cons.mp h.nd
  apply List.nodup_cons.mpr
  refine ⟨?_,Y.nodup_toList.append hv ?_⟩
  · exact fun e ↦ (List.mem_append.mp e).elim (fun b ↦ h.free x (by simp)
      (hy (Finset.mem_toList.mp b))) nx
  · exact List.disjoint_left.mpr fun z hz hz' ↦ h.free z (by simp [hz'])
      (hy (Finset.mem_toList.mp hz))

theorem Fresh.advance (h : Fresh k F (x::V) P S) (hy : Y ⊆ F) :
    Fresh (k+Y.card) (F \ Y) (Y.toList++V) P (rest x S) := by
  have a := h.nd_step hy
  rw [List.nodup_cons] at a
  refine ⟨?_,by simpa [List.append_assoc] using a.2,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset hy,← Nat.sub_sub]
    exact Nat.sub_le_sub_right h.large _
  · intro z hz hz'
    obtain ⟨f,g⟩ := Finset.mem_sdiff.mp hz'
    rw [List.append_assoc,List.mem_append] at hz
    exact hz.elim (fun b ↦ g (Finset.mem_toList.mp b))
      (fun b ↦ h.free z (List.mem_cons_of_mem _ b) f)
  · intro z hz e he
    obtain ⟨y,b,eq⟩ := Set.mem_toFinset.mp he
    have f := (Finset.mem_sdiff.mp (Finset.mem_toList.mp b)).1
    have hz' : z ∈ x::V ∨ z ∈ F := by
      rcases hz with hv|hf
      · rcases List.mem_append.mp hv with hv|hv
        · exact Or.inr (hy (Finset.mem_toList.mp hv))
        · exact Or.inl (List.mem_cons_of_mem _ hv)
      · exact Or.inr (Finset.mem_sdiff.mp hf).1
    refine Finset.mem_filter.mpr ⟨h.full z hz' (Set.mem_toFinset.mpr
      ⟨y,Finset.mem_toList.mpr f,eq⟩),?_⟩
    rw [eq,Sym2.mem_iff]
    have nx := h.free x (by simp)
    rintro (rfl|rfl)
    · exact hz.elim (fun hv ↦ a.1 (by simp [List.mem_append] at hv ⊢; tauto))
        (fun hf ↦ nx (Finset.mem_sdiff.mp hf).1)
    · exact nx f

def Valid (c : ℝ) (ts : List Tree) := ∀ k : ℕ, ∃ a : ℕ → ℝ,
    Tendsto a atTop (𝓝 (massF c ts)) ∧ (∀ n, 0 ≤ a n) ∧
    ∀ {n : ℕ} {F : Finset (Fin n)} {V P : VList n} {S : Finset (Edge n)},
      Fresh k F V P S → V.length = ts.length →
        a n ≤ avg (density n c) S (hit ts V P)

theorem avg_mono_on {α : Type} [Fintype α] (q : I) (S : Finset α)
    (f g : Set α → ℝ) (h : ∀ T : Finset α, T ⊆ S → f T ≤ g T) :
    avg q S f ≤ avg q S g := by
  rw [avg_sum,avg_sum]
  exact Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_left
    (h T (Finset.mem_powerset.mp hT)) (coins_nn _ _ _)


theorem valid (hc : 0 ≤ c) (ts : List Tree) : Valid c ts := by
  induction ts using inductionF with
  | a =>
    intro k
    refine ⟨fun _ ↦ 1,by simp [massF],fun _ ↦ zero_le_one,?_⟩
    intro n F V P S h len
    have ev : V = [] := List.length_eq_zero_iff.mp len
    subst V
    have eq : hit [] ([] : VList n) P = fun _ ↦ 1 := funext fun _ ↦ ite_eq_left Forest.nil
    rw [eq]
    simp [avg]
  | t ts ih =>
    intro k
    obtain ⟨a,cv,nn,low⟩ := ih k
    refine ⟨a,by simpa [massF,weight] using cv,nn,?_⟩
    intro n F V P S h len
    cases V with
    | nil => simp at len
    | cons x V =>
      refine (low h.tip (by simpa using len)).trans (avg_mono_on _ _ _ _ ?_)
      intro T _
      unfold hit
      split
      · rename_i hh
        rw [ite_eq_left (.tip hh)]
      · split <;> norm_num
  | @g d b ts ih =>
    intro k
    obtain ⟨a,cv,nn,low⟩ := ih (k+d)
    refine ⟨fun n ↦ rateSeq c k d n*a n,?_,fun n ↦ mul_nonneg (rateSeq_nn ..) (nn n),?_⟩
    · simpa [massF,weight,List.map_ofFn,List.prod_ofFn,Function.comp_def,mul_assoc]
        using (rateSeq_limit hc k d).mul cv
    intro n F V P S h len
    cases V with
    | nil => simp at len
    | cons x V =>
      apply exposure _ k d (h.free x (by simp)) h.large
        (h.full x (by simp)) _ (hit_nn _ _ _) _ (nn n)
      intro Y hy
      obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hy
      have hh := h.advance sub
      rw [card] at hh
      simp only [List.length_cons,Nat.succ.injEq] at len
      refine (low hh (by simp [len,card])).trans (avg_mono_on _ _ _ _ ?_)
      intro T ht
      unfold hit
      split
      · rename_i g
        rw [ite_eq_left (Forest.grow Y card (no_root ht) (h.nd_step sub) g)]
      · split <;> norm_num

theorem pair_fresh (e : Edge n) :
    Fresh 2 (Finset.univ \ {u e,v e}) [u e,v e] [] (Finset.univ.erase e) := by
  constructor
  · simpa [diff] using Finset.le_card_sdiff ({u e,v e} : Finset (Fin n)) Finset.univ
  · simp [diff]
  · intro z hz
    simp at hz
    rcases hz with rfl|rfl <;> simp
  · intro z _ a ha
    obtain ⟨y,hy,eq⟩ := Set.mem_toFinset.mp ha
    simp only [Finset.mem_toList,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at hy
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    rw [endpoints,Sym2.eq_iff] at eq
    exact hy.2 (eq.elim (fun h ↦ Or.inr h.2.symm) (fun h ↦ Or.inl h.1.symm))

theorem pair_lower (hc : 0 ≤ c) (t r : Tree) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (weight c t*weight c r)) ∧
    ∀ n (e : Edge n), a n ≤ avg (density n c) (Finset.univ.erase e)
      (hit [t,r] [u e,v e] []) := by
  obtain ⟨a,cv,_,h⟩ := valid hc [t,r] 2
  exact ⟨a,by simpa [massF] using cv,fun _ e ↦ h (pair_fresh e) rfl⟩
end Local
end LongCycles
