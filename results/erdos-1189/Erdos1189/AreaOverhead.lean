module
public import Erdos1189.AreaGroupCode
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- All actual period and ordered-group codes, with dependent digit types.
This roster is finite even before the modulus row classes are enumerated. -/
noncomputable def areaOverheadRoster (k : ℕ) : Finset (Σ N : ℕ,List (Finset (Digit N))) := by
  classical
  exact (costUniverse k).sigma fun N=>groupCodeRoster (Digit N) k

/-- The uniform finite overhead for period exponent code plus ordered
partition label word is at most (k+1)^(2(k+1)). -/
theorem areaOverheadRoster_card (k : ℕ) :
    (areaOverheadRoster k).card≤(k+1)^(2*(k+1)) := by
  classical
  unfold areaOverheadRoster
  rw [Finset.card_sigma]
  have hTerm : ∀ N∈costUniverse k,(groupCodeRoster (Digit N) k).card≤(k+1)^(k+1) := by
    intro N hN
    have hc := (mem_costUniverse k N).mp hN |>.2
    have hd := digit_card_le_cost N
    exact (groupCodeRoster_card (Digit N) k).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _ ≤ ∑ N∈costUniverse k,(k+1)^(k+1) := Finset.sum_le_sum hTerm
    _ = (costUniverse k).card*(k+1)^(k+1) := by simp
    _ ≤ (k+1)^(k+1)*(k+1)^(k+1) := Nat.mul_le_mul_right _ (costUniverse_card_bound k)
    _ = (k+1)^(2*(k+1)) := by rw [← pow_add]; congr 1; omega

/-- The exact real exponential form of the finite overhead. -/
theorem areaOverheadRoster_exp_bound (k : ℕ) :
    ((areaOverheadRoster k).card:ℝ)≤Real.exp (2*((k:ℝ)+1)*Real.log ((k:ℝ)+1)) := by
  have h : ((areaOverheadRoster k).card:ℝ)≤(((k+1:ℕ):ℝ)^(2*(k+1))) := by exact_mod_cast areaOverheadRoster_card k
  have hp : 0<((k+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  rw [← Real.exp_log hp,← Real.exp_natCast_mul] at h
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using h

/-- Every genuine ordered-group run of an irreducible k-set is represented
by the overhead roster, with its exact common period and actual groups. -/
theorem AreaGroupRun.mem_overheadRoster (S : Finset ℕ) (hI : Irreducible S) (k : ℕ)
    (hcard : S.card=k) (L : ℕ) (U : Finset (Digit (commonPeriod S)))
    (steps : List (AreaGroupStep (commonPeriod S))) (remaining : Finset ℕ)
    (h : AreaGroupRun (commonPeriod S) L U S steps remaining) :
    (⟨commonPeriod S,steps.map Prod.fst⟩ : Σ N : ℕ,List (Finset (Digit N))) ∈ areaOverheadRoster k := by
  classical
  have hN := commonPeriod_mem_costUniverse S hI k hcard
  obtain ⟨hDis,hLen,_⟩ := h.group_code_properties
  have hU := Finset.card_le_univ U
  have hD := digit_card_le_cost (commonPeriod S)
  have hCost := (mem_costUniverse k _).mp hN |>.2
  have hLen' : (steps.map Prod.fst).length≤k := by omega
  exact Finset.mem_sigma.mpr ⟨hN,groupCodeRoster_mem k _ hLen' hDis⟩

end Erdos1189
