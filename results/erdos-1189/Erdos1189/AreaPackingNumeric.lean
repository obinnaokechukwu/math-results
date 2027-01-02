module
public import Erdos1189.AreaPrefixBound
public import Erdos1189.PackedModuliCount
public import Erdos1189.PrefixFiberCost
public import Erdos1189.AvailableMassError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Explicit numerical log bound on the actual prefix-fibre product.
Only 2 and 3 incur the separate O(log k) charge. -/
theorem area_packing_numeric (N k:ℕ) (hk:1≤k)
    (hDcard:Fintype.card (Digit N)≤k)
    (hP:∀ p∈N.primeFactors,p≤k)
    (D:Finset (Digit N)) (s:ℝ) (hs:0≤s)
    (hcost:packWeight (areaDigitWeight N) D≤s) :
    (∏ p∈N.primeFactors,(((digitFiber D p).card:ℝ)+1))≤
      Real.exp (areaHeight s+1+Real.log (k:ℝ)+2*Real.log ((k:ℝ)+1)) := by
  classical
  let P:=N.primeFactors
  let Q:=P.filter (fun p=>5≤p)
  let R:=P.filter (fun p=>¬5≤p)
  let e:ℕ→ℕ:=fun p=>(digitFiber D p).card
  have hQp:∀ p∈Q,p.Prime∧5≤p:=by
    intro p hp
    have hh:=mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hh.1,hh.2⟩
  have hE (p:ℕ):e p≤k:=by
    exact (card_le_card (filter_subset _ D)).trans ((card_le_univ D).trans hDcard)
  have hC: (∑ p∈Q,(e p:ℝ)*((p:ℝ)-2))=packWeight (areaDigitWeight N) D :=
    (areaDigitWeight_fiber_cost N D).symm
  have hRise:=area_prefix_rise_bound Q e s hQp hs (hC.trans_le hcost)
  have hHarm: (∑ p∈Q,1/((p:ℝ)-2))≤1+Real.log (k:ℝ) := by
    let J:=Q.image (fun p=>p-2)
    have hJ:J⊆Icc 1 k:=by
      intro d hd
      obtain ⟨p,hp,rfl⟩:=mem_image.mp hd
      have h5:5≤p:=(hQp p hp).2
      have hpk:p≤k:=hP p (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have he:(∑ p∈Q,1/((p:ℝ)-2))=∑ d∈J,1/(d:ℝ):=by
      unfold J
      rw [sum_image (fun a ha b hb h=>by
        have ha5:5≤a:=(hQp a ha).2
        have hb5:5≤b:=(hQp b hb).2
        omega)]
      apply sum_congr rfl
      intro p hp
      rw [Nat.cast_sub (show 2≤p by have := (hQp p hp).2;omega)]
      norm_num
    rw [he]
    have h : (∑ d∈J,1/(d:ℝ))≤∑ d∈Icc 1 k,1/(d:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _=>by positivity)
    have hh:=cutoffHarmonic_real_bounds (show 1≤(k:ℝ) by exact_mod_cast hk)
    rw [Nat.floor_natCast] at hh
    exact h.trans hh.2
  have hR:R⊆({2,3}:Finset ℕ):=by
    intro p hp
    have hh:=mem_filter.mp hp
    have hprime:=Nat.prime_of_mem_primeFactors hh.1
    have h2:=hprime.two_le
    have h4:p≠4:=by intro he;subst p;exact (show ¬Nat.Prime 4 by decide) hprime
    simpa only [mem_insert,mem_singleton] using (show p=2∨p=3 by omega)
  have hRcard:R.card≤2:=by have hh:=card_le_card hR;norm_num at hh;exact hh
  have hRsum:(∑ p∈R,Real.log ((e p:ℝ)+1))≤2*Real.log ((k:ℝ)+1):=by
    have hk0:0≤Real.log ((k:ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    calc
      _ ≤ ∑ p∈R,Real.log ((k:ℝ)+1) := sum_le_sum (fun p _=>
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ (hE p)))
      _ = (R.card:ℝ)*Real.log ((k:ℝ)+1) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hRcard) hk0
  have hsum:(∑ p∈P,Real.log ((e p:ℝ)+1))≤areaHeight s+1+Real.log (k:ℝ)+2*Real.log ((k:ℝ)+1):=by
    have he:=sum_filter_add_sum_filter_not P (fun p=>5≤p) (fun p=>Real.log ((e p:ℝ)+1))
    change (∑ p∈Q,Real.log ((e p:ℝ)+1))+(∑ p∈R,Real.log ((e p:ℝ)+1))=_ at he
    rw [←he]
    linarith
  have hPos:0<(∏ p∈P,((e p:ℝ)+1)):=prod_pos (fun _ _=>by positivity)
  have hlog : Real.log (∏ p∈P,((e p:ℝ)+1)) =
      ∑ p∈P,Real.log ((e p:ℝ)+1) := Real.log_prod (fun _ _=>by positivity)
  have hh:=Real.exp_le_exp.mpr (hlog.trans_le hsum)
  rw [Real.exp_log hPos] at hh
  exact hh

end Erdos1189
