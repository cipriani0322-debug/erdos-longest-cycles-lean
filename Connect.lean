module
public import Cross
public import Assembly
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology unitInterval ENNReal
namespace LongCycles

variable {n m t l r Q : ℕ} {G : Graph n}

theorem exponent_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hn : b < n)
    (hq : 0 < Q) (ht : 0 < t) (hl : l = Q*t)
    (big : 5*(Q:ℝ)^4 ≤ (b-a)*l) (hr : n ≤ r*(Q*l)) (hm : m*l ≤ n) :
    (4:ℝ)^m * (1-(b-a)/(n-a))^((r*t)*(r*t)) ≤ exp (-(1/(l:ℝ))*n) := by
  have np : (0:ℝ) < n := by linarith
  have ap : 0 < (n:ℝ)-a := by linarith
  have lp : (0:ℝ) < l := by rw [hl]; positivity
  have qp : (0:ℝ) < Q := by positivity
  have bp := sub_pos.mpr hab
  have e : (n:ℝ) ≤ (r*t:ℕ)*(Q:ℝ)^2 := by
    have ee : n ≤ r*t*Q^2 := hr.trans_eq (by rw [hl]; ring)
    exact_mod_cast ee
  have low : 5*(n:ℝ)/l ≤ ((r*t:ℕ):ℝ)^2*((b-a)/(n-a)) := by
    calc
      _ ≤ ((n:ℝ)/(Q:ℝ)^2)^2 * ((b-a)/n) := by
        field_simp
        linarith
      _ ≤ _ := by
        have d : (n:ℝ)/(Q:ℝ)^2 ≤ (r*t:ℕ) := (div_le_iff₀ (by positivity)).mpr e
        have dd : (b-a)/n ≤ (b-a)/(n-a) :=
          div_le_div_of_nonneg_left bp.le ap (by linarith)
        gcongr
  have up : (m:ℝ) ≤ n/(l:ℝ) :=
    (le_div_iff₀ lp).mpr (by exact_mod_cast hm)
  have ub : (4:ℝ)^m ≤ exp (m*4) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 4]) _
  have p0 : 0 ≤ 1-(b-a)/(n-a) := sub_nonneg.mpr ((div_le_one ap).mpr (by linarith))
  have miss : (1-(b-a)/(n-a))^((r*t)*(r*t)) ≤
      exp (((r*t:ℕ):ℝ)^2 * (-((b-a)/(n-a)))) := by
    rw [sq,← Nat.cast_mul,exp_nat_mul]
    exact pow_le_pow_left₀ p0 (by linarith [add_one_le_exp (-((b-a)/(n-a)))]) _
  apply le_trans (mul_le_mul ub miss (pow_nonneg p0 _) (exp_pos _).le)
  rw [← exp_add,exp_le_exp,show -(1/(l:ℝ))*n = -((n:ℝ)/l) by ring]
  rw [show 5*(n:ℝ)/l = 5*((n:ℝ)/l) by ring] at low
  linarith

theorem loss_bound {A B : ℕ} (h : Q*A ≤ Q*(m*l+B)+n)
    (hu : m*l ≤ n) (hs : Q*B ≤ n) (hr : r*(Q*l) ≤ 2*n) (hl : l = Q*t)
    (ht : 2*t ≤ l) : Q*A ≤ Q*((m-4*r)*(l-2*t)) + 12*n := by
  have loss : m*l ≤ (m-4*r)*(l-2*t) + 4*r*l + 2*m*t := by
    calc
      _ = m*(l-2*t) + 2*m*t := by
        conv => lhs; rhs; rw [← Nat.sub_add_cancel ht]
        ring
      _ ≤ (m-4*r+4*r)*(l-2*t) + 2*m*t :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ ≤ _ := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _) _
  have a := Nat.mul_le_mul_left Q loss
  rw [Nat.mul_add,Nat.mul_add,show Q*(4*r*l)=4*(r*(Q*l)) by ring,
    show Q*(2*m*t)=2*(m*l) by rw [hl]; ring] at a
  rw [Nat.mul_add] at h
  omega


theorem connector : Connector := by
  intro a b ε ha hab he
  obtain ⟨Q,hQ⟩ := exists_nat_gt (max 6 (12/ε))
  obtain ⟨hQ6,hQε⟩ := max_lt_iff.mp hQ
  have hq : 6 < Q := by exact_mod_cast hQ6
  have qp : 0 < Q := by omega
  have qpos : (0:ℝ) < Q := by positivity
  have hε := (div_lt_iff₀ he).mp hQε
  obtain ⟨t,ht'⟩ := exists_nat_gt (5*(Q:ℝ)^4/(b-a))
  have bp := sub_pos.mpr hab
  have ht : 0 < t := by exact_mod_cast (show (0:ℝ) < t by exact lt_trans (by positivity) ht')
  let l := Q*t
  have lp : 0 < l := by unfold l; positivity
  have hl : 2*t+3 ≤ l := by unfold l; nlinarith
  have big : 5*(Q:ℝ)^4 ≤ (b-a)*l := by
    have htl : (t:ℝ) ≤ l := by exact_mod_cast (show t ≤ l by unfold l; nlinarith)
    exact ((div_lt_iff₀ bp).mp ht').le.trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left htl bp.le))
  refine ⟨l,Q*l,1/(Q:ℝ),1/(l:ℝ),by nlinarith,by positivity,by positivity,?_⟩
  filter_upwards [eventually_large b,eventually_ge_atTop (Q*l)] with n hn hn'
  intro G hG
  have np : (0:ℝ) < n := by linarith
  have dn : (0:ℝ) < (Q*l:ℕ) := by positivity
  let r := ⌈(n:ℝ)/(Q*l:ℕ)⌉₊
  have hr : 1 ≤ r := Nat.lt_ceil.mpr (by simp; positivity)
  have hrl : n ≤ r*(Q*l) := by
    have a := (div_le_iff₀ dn).mp (Nat.le_ceil ((n:ℝ)/(Q*l:ℕ)))
    exact_mod_cast a
  have hru : r*(Q*l) ≤ 2*n := by
    have h : (r:ℝ) < n/((Q*l:ℕ):ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    have e := (lt_div_iff₀ dn).mp (show (r:ℝ)-1 < n/((Q*l:ℕ):ℝ) by linarith)
    have g : ((Q*l:ℕ):ℝ) ≤ n := by exact_mod_cast hn'
    exact_mod_cast (show (r:ℝ)*(Q*l:ℕ) ≤ 2*n by linarith)
  have hs : Q * short (Q*l) G ≤ n := by
    rw [one_div,inv_mul_eq_div] at hG
    have a := (lt_div_iff₀ qpos).mp hG
    rw [mul_comm]
    exact_mod_cast a.le
  obtain ⟨m,⟨p⟩,estimate⟩ := extract_lines G l (l+2) Q lp (by omega)
  have loss := loss_bound estimate p.size hs hru rfl (by omega : 2*t ≤ l)
  have ht' : 2*t ≤ l := by omega
  have ha' : 0 ≤ a := by linarith
  have expB := exponent_bound ha' hab hn qp ht rfl big hrl p.size
  have cross := p.crossing_bound ht' r ((b-a)*n/(n-a))
  rw [second_density ha' hab hn] at cross
  apply le_trans _ (cross.trans expB)
  refine measureReal_mono ?_
  intro J hj hc
  have good : (m-4*r)*(l-2*t) ≤ L (G ∪ J) := by
    by_cases sz : 4*r < m
    · exact p.splice hl J hr sz hc
    · rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]; omega
  have ub : Q * F (l+2) G ≤ Q * L (G ∪ J) + 12*n :=
    loss.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ good) _)
  have ub' : (Q:ℝ) * (F (l+2) G:ℝ) ≤ Q * (L (G ∪ J):ℝ) + 12*n := by exact_mod_cast ub
  change (L (G ∪ J):ℝ) < (F (l+2) G:ℝ) - ε*n at hj
  linarith [mul_lt_mul_of_pos_left hj qpos, mul_lt_mul_of_pos_right hε np]

universe u

/-- Remaining analytic construction isolated in Interpolation. -/
theorem from_tree (q : Interpolation) : Theorem12.{u} := from_two_inputs q connector

#print axioms connector
#print axioms from_tree
end LongCycles
