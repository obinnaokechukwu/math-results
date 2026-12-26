module
public import SharpSparseBases.WeightedParameters
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
namespace Parameters
variable {d:ℕ} (P:Parameters d)

/-- Exact source bound compensating arbitrarily large multiplicity exponents
by the actual number of marks per cell. -/
theorem w_div_g_bound (n:ℕ) (hA:1≤P.A n)
    (hJ:0≤P.J n) (hr:0<P.r n) (hm:P.r n≤P.m n) :
    P.w n/P.g n ≤ P.J n+(d+2:ℕ)*Real.log (P.m n/P.r n)+
      Real.log 2+(4*(d+1)+1:ℕ)*(Real.log 32+Real.log (P.A n)+2) := by
  have hg:1≤P.g n := by unfold g; exact one_le_pow₀ (by norm_num)
  have hv:P.v n+1≤2^P.v n := by
    induction P.v n with
    | zero=>decide
    | succ k ih=>rw [pow_succ]; omega
  have hv' : (P.v n:ℝ)≤P.g n := by
    unfold g
    exact_mod_cast (show P.v n≤2^P.v n by omega)
  have hlogv:Real.log ((P.v n:ℝ)+1)≤P.v n := by
    linarith [Real.log_le_sub_one_of_pos (show 0<(P.v n:ℝ)+1 by positivity)]
  have hlogv':Real.log ((P.v n:ℝ)+1)/P.g n≤1 :=
    (div_le_iff₀ (zero_lt_one.trans_le hg)).mpr (by simpa using hlogv.trans hv')
  have hlogg:Real.log (P.g n)/P.g n≤Real.log 2 := by
    unfold g at *
    rw [Real.log_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm (Real.log 2)]
    exact mul_le_mul_of_nonneg_right hv' (Real.log_nonneg (by norm_num))
  have hlogP:Real.log (P.loss n)=Real.log 32+Real.log (P.A n)+2*Real.log ((P.v n:ℝ)+1) := by
    unfold loss
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by linarith),Real.log_pow]
    norm_num
  have hbase:0≤P.J n+(d+2:ℕ)*Real.log (P.m n/P.r n) := by
    exact add_nonneg hJ (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((le_div_iff₀ hr).mpr (by simpa using hm))))
  have hconst:0≤Real.log 32+Real.log (P.A n) := add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg hA)
  have h1:=div_le_self hbase hg
  have h2:=div_le_self hconst hg
  unfold w
  rw [hlogP]
  simp only [add_div,mul_div_assoc] at *
  nlinarith [mul_le_mul_of_nonneg_left (show (Real.log 32/P.g n+Real.log (P.A n)/P.g n)+2*(Real.log ((P.v n:ℝ)+1)/P.g n)≤Real.log 32+Real.log (P.A n)+2 by linarith) (Nat.cast_nonneg (4*(d+1)+1))]

end Parameters

/-- Exact source logarithmic telescope: every request index contributes at most
one copy of its decreasing logarithmic remaining-count cost. -/
theorem log_telescope_range (m:ℕ) :
    ∑ i∈Finset.range m,Real.log ((m:ℝ)/((i:ℝ)+1)) ≤ m := by
  induction m with
  | zero=>simp
  | succ m ih =>
    by_cases hm:m=0
    · subst m; norm_num
    have hmp:0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [Finset.sum_range_succ]
    push_cast
    simp only [div_self (by positivity : (m:ℝ)+1≠0),Real.log_one,add_zero]
    have hpoint (i:ℕ) : Real.log (((m:ℝ)+1)/((i:ℝ)+1)) =
        Real.log ((m:ℝ)/((i:ℝ)+1))+Real.log (((m:ℝ)+1)/m) := by
      rw [←Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    simp_rw [hpoint,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    have hl := Real.log_le_sub_one_of_pos (show 0<((m:ℝ)+1)/m by positivity)
    have hh:=mul_le_mul_of_nonneg_left hl hmp.le
    have he : (m:ℝ)*(((m:ℝ)+1)/m-1)=1 := by field_simp; ring
    rw [he] at hh
    linarith

theorem log_telescope (m:ℕ) :
    ∑ i∈Finset.Ioc 0 m,Real.log ((m:ℝ)/i) ≤ m := by
  classical
  have he : (∑ i∈Finset.Ioc 0 m,Real.log ((m:ℝ)/i)) =
      ∑ i∈Finset.range m,Real.log ((m:ℝ)/((i:ℝ)+1)) := by
    symm
    apply Finset.sum_bij (fun i _=>i+1)
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp [Finset.mem_Ioc];omega
    · intro i _ j _ h;omega
    · intro i hi
      have hh:=Finset.mem_Ioc.mp hi
      exact ⟨i-1,Finset.mem_range.mpr (by omega),by omega⟩
    · intro i _;push_cast;rfl
  rw [he]
  exact log_telescope_range m

theorem descending_cost_bound (m r j h:ℕ) (hm:0<m) (_hr:r≤m) (hj:j≤r) (J:ℝ) :
    (j:ℝ)*(J+(h:ℝ)*Real.log ((m:ℝ)/r))≤
      ∑ i∈Finset.Ioc (r-j) r,(J+(h:ℝ)*Real.log ((m:ℝ)/i)) := by
  classical
  have he: (Finset.Ioc (r-j) r).card=j := by simp; omega
  calc
    _ = ∑ _i∈Finset.Ioc (r-j) r,(J+(h:ℝ)*Real.log ((m:ℝ)/r)) := by simp [Finset.sum_const,nsmul_eq_mul,he];ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hi0 : 0 < i := by have := (Finset.mem_Ioc.mp hi).1; omega
      have hiR : i ≤ r := (Finset.mem_Ioc.mp hi).2
      have hR : 0 < r := hi0.trans_le hiR
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg h)
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hiR)

end SharpSparseBases.WeightedAsymptotic
