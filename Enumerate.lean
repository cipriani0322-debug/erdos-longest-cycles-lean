module
public import Slots
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles


namespace Matching
open scoped Classical
variable {n k K : ℕ} {G : Graph n} {H : Finset (Edge n)} {V : Finset (Fin n)}


def initial (K : ℕ) (V : Finset (Fin n)) : State n :=
  ⟨cap V,-((2*(K:ℤ)-1)*V.card)⟩

def start (K n : ℕ) := (Finset.univ : Finset (Fin n)).powerset.toList.map (initial K)

def run (K : ℕ) : List (Edge n) → List (State n)
  | [] => start K n
  | e :: E => (run K E).flatMap (expand K e)

theorem run_perm {E D : List (Edge n)} (h : E.Perm D) (K : ℕ) (f : State n → ℝ) :
    total (run K E) f = total (run K D) f := by
  induction h generalizing f with
  | nil => rfl
  | cons a h ih => rw [run,run,total_bind,total_bind,ih]
  | swap a b E =>
    simp only [run,total_bind]
    congr 1
    funext s
    exact expand_comm _ _ _ _ _
  | trans _ _ ih1 ih2 => exact (ih1 f).trans (ih2 f)

def edges (G : Graph n) := Finset.univ.filter (fun e ↦ e ∈ G)
@[simp] theorem in_edges (G : Graph n) (e : Edge n) : e ∈ edges G ↔ e ∈ G := by simp [edges]
def space (K : ℕ) (G : Graph n) := run K (edges G).toList

theorem total_insert (K : ℕ) {e : Edge n} (he : e ∉ G) (f : State n → ℝ) :
    total (space K (insert e G)) f =
    total (space K G) (fun s ↦ total (expand K e s) f) := by
  have perm : (edges (insert e G)).toList.Perm (e :: (edges G).toList) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      (List.nodup_cons.mpr ⟨by simpa using he,Finset.nodup_toList _⟩)).mpr
    intro x
    simp
  exact (run_perm perm K f).trans (total_bind _ _ f)

def Bnd (s : State n) := ∀ x, s.slots x ≤ 2

theorem act_bnd {s : State n} (b : Bnd s) (a : Move n) : Bnd (act s a) :=
  fun x ↦ (Nat.sub_le _ _).trans (b x)

theorem bnd (K : ℕ) (E : List (Edge n)) (s : State n) (hs : s ∈ run K E) : Bnd s := by
  induction E generalizing s with
  | nil =>
    obtain ⟨V,_,rfl⟩ := List.mem_map.mp hs
    exact cap_le V
  | cons e E ih =>
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hs
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
    exact act_bnd (ih _ ht) _

theorem expansion_size (K : ℕ) (e : Edge n) {s : State n} (b : Bnd s) :
    (expand K e s).length ≤ 2^5 := by
  rw [expand_eq]
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  have hu := b (u e)
  have hv := b (v e)
  have h := Nat.mul_le_mul hu hv
  omega

theorem flat_len {α β : Type} (L : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a ∈ L, (f a).length ≤ m) : (L.flatMap f).length ≤ m*L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))) (h a (by simp))

theorem run_size (K : ℕ) (E : List (Edge n)) :
    (run K E).length ≤ 2^(n+5*E.length) := by
  induction E with
  | nil => simp [run,start]
  | cons e E ih =>
    rw [run,List.length_cons,show n+5*(E.length+1) = 5+(n+5*E.length) by omega,pow_add]
    exact (flat_len _ _ _ (fun s hs ↦ expansion_size K e (bnd K E s hs))).trans
      (Nat.mul_le_mul_left _ ih)

theorem space_size (K : ℕ) (G : Graph n) :
    (space K G).length ≤ 2^(n+5*G.ncard) := by
  have h := run_size K (edges G).toList
  rw [Finset.length_toList] at h
  rw [show G = (edges G : Graph n) by ext; simp,Set.ncard_coe_finset]
  rw [show (↑(edges G) : Graph n) = G by ext; simp]
  exact h

end Matching
end LongCycles
