module
public import Erdos1189.AreaModel
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

/-- At index j the threshold admits exactly the primes in [5,1+Tℓ_j]. -/
noncomputable def thresholdPrimeFiber (T:ℝ) (j:ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊1+T*segmentGain j⌋₊).filter (fun p=>5≤p)

theorem slopeRoster_index_le {T:ℝ} (hT:0≤T) {q:AreaSegment} (hq:q∈slopeRoster T) :
    q.val.2≤⌈T⌉₊ := by
  have h:= (mem_slopeRoster T q).mp hq
  have hj0:0<(q.val.2:ℝ):=by exact_mod_cast q.property.2.2
  have ht:4≤T/(q.val.2:ℝ) := calc
    4≤areaSegmentCost q := areaSegmentCost_ge q
    _ ≤ T*areaSegmentGain q := h
    _ ≤ T*(1/(q.val.2:ℝ)) := mul_le_mul_of_nonneg_left (segmentGain_bounds q.property.2.2).2 hT
    _ = _ := by simp only [div_eq_mul_inv,one_mul]
  have hh:4*(q.val.2:ℝ)≤T:=(le_div_iff₀ hj0).mp ht
  have hj:(q.val.2:ℝ)≤T:=by linarith
  exact_mod_cast hj.trans (Nat.le_ceil _)

/-- Exact finite reindexing of the actual slope roster by digit indices
and prime fibres. No prime or index is omitted or counted twice. -/
theorem slopeRoster_sum {R:Type*} [AddCommMonoid R] {T:ℝ} (hT:0≤T)
    (f:ℕ→ℕ→R) :
    (∑ q∈slopeRoster T, f q.val.1 q.val.2) =
      ∑ j∈Icc 1 ⌈T⌉₊, ∑ p∈thresholdPrimeFiber T j,f p j := by
  classical
  rw [Finset.sum_sigma']
  refine sum_bij (i:=fun q _=> (⟨q.val.2,q.val.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro q hq
    have h := (mem_slopeRoster T q).mp hq
    rw [mem_sigma]
    refine ⟨mem_Icc.mpr ⟨q.property.2.2,slopeRoster_index_le hT hq⟩,?_⟩
    unfold thresholdPrimeFiber
    rw [mem_filter,Nat.mem_primesLE]
    refine ⟨⟨?_,q.property.1⟩,q.property.2.1⟩
    have hz:0≤1+T*segmentGain q.val.2:=by
      have := areaSegmentGain_pos q
      exact add_nonneg (by norm_num) (mul_nonneg hT this.le)
    apply (Nat.le_floor_iff hz).mpr
    unfold areaSegmentCost areaSegmentGain at h
    linarith
  · intro q hq r hr he
    apply Subtype.ext
    exact congrArg (fun z:Σ _ : ℕ,ℕ => (z.2,z.1)) he
  · intro z hz
    rcases z with ⟨j,p⟩
    rw [mem_sigma,mem_Icc,thresholdPrimeFiber,mem_filter,Nat.mem_primesLE] at hz
    let q:AreaSegment:=⟨(p,j),hz.2.1.2,hz.2.2,hz.1.1⟩
    refine ⟨q,(mem_slopeRoster T q).mpr ?_,rfl⟩
    have hG:=segmentGain_pos (show 0<j from hz.1.1)
    have hz0:0≤1+T*segmentGain j:=by positivity
    have hp: (p:ℝ)≤1+T*segmentGain j := (Nat.le_floor_iff hz0).mp hz.2.1.1
    change (p:ℝ)-1≤T*segmentGain j
    linarith
  · intro q hq
    rfl

theorem areaThresholdCost_prime_fibers {T:ℝ} (hT:0≤T) :
    areaThresholdCost T=
      ∑ j∈Icc 1 ⌈T⌉₊, ∑ p∈thresholdPrimeFiber T j,((p:ℝ)-1) :=
  by
    change (∑ q∈slopeRoster T,((q.val.1:ℝ)-1))=_
    exact slopeRoster_sum hT (fun p _=>(p:ℝ)-1)

theorem areaThresholdValue_prime_fibers {T:ℝ} (hT:0≤T) :
    areaThresholdValue T=
      ∑ j∈Icc 1 ⌈T⌉₊, (thresholdPrimeFiber T j).card * segmentGain j := by
  change (∑ q∈slopeRoster T,segmentGain q.val.2)=_
  rw [slopeRoster_sum hT (fun _ j=>segmentGain j)]
  apply sum_congr rfl
  intro j hj
  simp [nsmul_eq_mul]

/-- The constant in the manuscript, with j indexed from one. -/
noncomputable def areaTau : ℝ := ∑' n:ℕ,(segmentGain (n+1))^2

theorem areaTau_summable : Summable (fun n:ℕ=>(segmentGain (n+1))^2) := by
  have hs:Summable (fun n:ℕ=>1/((n+1:ℕ):ℝ)^2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ)))
  apply Summable.of_nonneg_of_le (fun _=>by positivity) _ hs
  intro n
  have hg:=segmentGain_pos (Nat.zero_lt_succ n)
  have h:= (segmentGain_bounds (Nat.zero_lt_succ n)).2
  have he:(1/((n+1:ℕ):ℝ))^2=1/((n+1:ℕ):ℝ)^2 := by rw [div_pow,one_pow]
  rw [←he]
  exact pow_le_pow_left₀ hg.le h _

theorem areaTau_pos : 0<areaTau := by
  have h0:0<(segmentGain 1)^2:=pow_pos (segmentGain_pos (by decide)) _
  exact h0.trans_le (areaTau_summable.le_tsum 0 (fun _ _=>by positivity))

end Erdos1189
