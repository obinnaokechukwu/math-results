module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter
open scoped BigOperators Topology
namespace TuranConvex

private theorem dyadicGeomSum (q : ℝ) (hq₀ : 0≤q) (hq₁ : q<1) (N : ℕ) :
    (∑ j ∈ Finset.range N, q^j)≤1/(1-q) := by
  have hE (n : ℕ) : (1-q)*(∑ j ∈ Finset.range n, q^j)=1-q^n := by
    induction n with
    | zero => simp only [Finset.range_zero,Finset.sum_empty,mul_zero,pow_zero,sub_self]
    | succ n hn =>
      rw [Finset.sum_range_succ,mul_add,hn,pow_succ]
      ring
  apply (le_div_iff₀ (sub_pos.mpr hq₁)).mpr
  rw [mul_comm,hE]
  exact sub_le_self _ (pow_nonneg hq₀ _)

/-- Uniform finite partial sum for the actual two-regime dyadic annular
majorant, after rescaling radii by sqrt(|t|). Positive a covers the
small side and positive b covers the large side. Constants do not
depend on the starting scale or on how many annuli are retained. -/
public theorem manuscript_dyadic_annular_majorant_uniform_partial_sum
    (x : ℝ) (hx : 0<x) (a b : ℕ) (ha : 0<a) (hb : 0<b) (N : ℕ) :
    let r : ℝ := 1/2
    let y := fun j : ℕ => x*r^j
    (∑ j ∈ Finset.range N, min ((y j)^a) (((y j)⁻¹)^b)) ≤
      1/(1-r^a)+1/(1-r^b) := by
  intro r y
  have hr : 0<r := by norm_num [r]
  have hr₁ : r<1 := by norm_num [r]
  have hy (j : ℕ) : 0<y j := mul_pos hx (pow_pos hr _)
  have hSmall (k : ℕ) (hk : 0<k) : r^k<1 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr₁.le) hr.le).trans_lt
      (by simpa only [one_mul] using hr₁)
  have hLim : Tendsto y atTop (𝓝 0) := by
    simpa only [y,mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁)
  have hx₀ : ∃ j : ℕ, y j≤1 := by
    obtain ⟨j,hj⟩ := eventually_atTop.1 (hLim.eventually (gt_mem_nhds (show 0<(1:ℝ) from zero_lt_one)))
    exact ⟨j,(hj j le_rfl).le⟩
  let n := Nat.find hx₀
  let m := min n N
  let f := fun j : ℕ => min ((y j)^a) (((y j)⁻¹)^b)
  have hn : y n≤1 := Nat.find_spec hx₀
  have hBefore (i : ℕ) (hi : i<n) : 1<y i :=
    lt_of_not_ge (fun hh => (not_le_of_gt hi) (Nat.find_min' hx₀ hh))
  have hAdd (i j : ℕ) : y (i+j)=y i*r^j := by simp only [y,pow_add,mul_assoc]
  have hPrefix (i : ℕ) (hi : i<m) : f i ≤ (r^b)^(m-1-i) := by
    have hm : m≤n := min_le_left _ _
    have hi' : i≤m-1 := by omega
    have hm' : m-1<n := by omega
    have hSub : i+(m-1-i)=m-1 := by omega
    have hRel : y (m-1)=y i*r^(m-1-i) := by rw [← hAdd,hSub]
    have hI : (y i)⁻¹≤r^(m-1-i) := (inv_le_iff_one_le_mul₀ (hy i)).mpr (by
      rw [mul_comm,← hRel]
      exact (hBefore (m-1) hm').le)
    calc
      _ ≤ ((y i)⁻¹)^b := min_le_right _ _
      _ ≤ (r^(m-1-i))^b := pow_le_pow_left₀ (inv_nonneg.mpr (hy i).le) hI _
      _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm (m-1-i)]
  have hPrefixSum : (∑ i ∈ Finset.range m, f i)≤1/(1-r^b) := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, (r^b)^(m-1-i) :=
        Finset.sum_le_sum (fun i hi => hPrefix i (Finset.mem_range.mp hi))
      _ = ∑ i ∈ Finset.range m, (r^b)^i := Finset.sum_range_reflect _ _
      _ ≤ _ := dyadicGeomSum _ (pow_nonneg hr.le _) (hSmall b hb) _
  have hSuffixSum : (∑ i ∈ Finset.range (N-m), f (m+i))≤1/(1-r^a) := by
    by_cases hM : m=N
    · rw [hM,Nat.sub_self,Finset.range_zero,Finset.sum_empty]
      exact div_nonneg zero_le_one (sub_nonneg.mpr (hSmall a ha).le)
    · have hNM : n≤N := by
        by_contra! h
        exact hM (min_eq_right h.le)
      have hm : m=n := min_eq_left hNM
      calc
        _ ≤ ∑ i ∈ Finset.range (N-m), (r^a)^i := by
          apply Finset.sum_le_sum
          intro i _
          have hi : y (m+i)≤r^i := by
            rw [hm,hAdd]
            exact (mul_le_mul_of_nonneg_right hn (pow_nonneg hr.le _)).trans_eq (one_mul _)
          calc
            _ ≤ (y (m+i))^a := min_le_left _ _
            _ ≤ (r^i)^a := pow_le_pow_left₀ (hy _).le hi _
            _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm i]
        _ ≤ _ := dyadicGeomSum _ (pow_nonneg hr.le _) (hSmall a ha) _
  have hSplit : (∑ j ∈ Finset.range N, f j) =
      (∑ i ∈ Finset.range m, f i)+(∑ i ∈ Finset.range (N-m), f (m+i)) := by
    have hm : m≤N := min_le_right _ _
    simpa only [Nat.add_sub_of_le hm] using Finset.sum_range_add f m (N-m)
  change (∑ j ∈ Finset.range N, f j)≤_
  rw [hSplit,add_comm]
  exact add_le_add hSuffixSum hPrefixSum

end TuranConvex
