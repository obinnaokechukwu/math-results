module
public import Erdos1189.SupplyDiscardBounds
public import Erdos1189.PrimeInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Uniform tail estimate using the telescoping difference
1/(q−1)−1/q, rather than any statement about the primes. -/
theorem supply_square_tail (Y N:ℕ) (hY:0<Y) (T:Finset ℕ)
    (hT:∀ q∈T,Y<q∧q≤Y+N) :
    (∑ q∈T,1/(q:ℝ)^2)≤1/(Y:ℝ)-1/((Y+N:ℕ):ℝ) := by
  induction N generalizing T with
  | zero =>
    have he:T=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hh:=hT q hq
      omega
    simp [he]
  | succ N ih =>
    let a:=Y+N+1
    have ha:0<(Y+N:ℕ):=by omega
    have hstep:1/(a:ℝ)^2≤1/((Y+N:ℕ):ℝ)-1/(a:ℝ):=by
      have haR:0<((Y+N:ℕ):ℝ):=by positivity
      have haR':0<(a:ℝ):=by positivity
      have he:(a:ℝ)=((Y+N:ℕ):ℝ)+1:=by simp [a]
      rw [he]
      field_simp
      nlinarith
    have hE:∀ q∈T.erase a,Y<q∧q≤Y+N:=by
      intro q hq
      have hh:=hT q (mem_of_mem_erase hq)
      have hn:=ne_of_mem_erase hq
      dsimp [a] at hn
      omega
    have hPrev:=ih (T.erase a) hE
    by_cases hm:a∈T
    · have hsum:=sum_erase_add T (fun q:ℕ=>1/(q:ℝ)^2) hm
      change _≤1/(Y:ℝ)-1/(a:ℝ)
      linarith
    · rw [erase_eq_of_notMem hm] at hPrev
      change _≤1/(Y:ℝ)-1/(a:ℝ)
      have hnon:0≤1/(a:ℝ)^2:=by positivity
      linarith

theorem supply_prime_square_tail (X Y:ℕ) (hY:0<Y) :
    (∑ q∈supplyPrimeSquares X Y,1/(q:ℝ)^2)≤1/(Y:ℝ) := by
  have h:=supply_square_tail Y X hY (supplyPrimeSquares X Y) (fun q hq=>
    ⟨(mem_filter.mp hq).2,(Nat.le_of_mem_primesLE (mem_filter.mp hq).1).trans (by omega)⟩)
  linarith [show 0≤1/((Y+X:ℕ):ℝ) by positivity]

/-- The number of distinct prime factors above the small-prime cutoff
is at most any positive integer h with δ h≥1. -/
theorem supply_large_factor_length (X n h:ℕ) (δ:ℝ) (hδ:0<δ)
    (hX:1<X) (hn:0<n) (hnX:n≤X) (hh:1≤δ*(h:ℝ)) :
    (supplyLargeFactors ⌊(X:ℝ)^δ⌋₊ n).card≤h := by
  let F:=supplyLargeFactors ⌊(X:ℝ)^δ⌋₊ n
  have hX0:0<(X:ℝ):=by exact_mod_cast (show 0<X by omega)
  have hX1:1<(X:ℝ):=by exact_mod_cast hX
  have hl:0<Real.log (X:ℝ):=Real.log_pos hX1
  have hSub:F⊆n.primeFactors:=filter_subset _ _
  have hD:(∏ q∈F,q)∣n:=(Finset.prod_dvd_prod_of_subset _ _ id hSub).trans (Nat.prod_primeFactors_dvd n)
  have hP0:0<∏q∈F,q:=prod_pos (fun q hq=>(Nat.prime_of_mem_primeFactors (hSub hq)).pos)
  have hP:((∏q∈F,q:ℕ):ℝ)≤(X:ℝ):=by exact_mod_cast (Nat.le_of_dvd hn hD).trans hnX
  have hlog:∑q∈F,Real.log (q:ℝ)≤Real.log (X:ℝ):=by
    have he:=Real.log_prod (s:=F) (f:=fun q:ℕ=>(q:ℝ))
      (fun q hq=>by exact_mod_cast (Nat.prime_of_mem_primeFactors (hSub hq)).ne_zero)
    rw [←he,←Nat.cast_prod]
    exact Real.log_le_log (by positivity) hP
  have hEach:∀ q∈F,δ*Real.log (X:ℝ)≤Real.log (q:ℝ):=by
    intro q hq
    have hf:= (mem_filter.mp hq).2
    have hlt:(X:ℝ)^δ<(q:ℝ):=by
      exact (Nat.floor_lt (by positivity)).mp hf
    have hL:=Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hlt.le
    rw [Real.log_rpow hX0] at hL
    linarith
  have hS:=sum_le_sum (fun q hq=>hEach q hq)
  rw [sum_const,nsmul_eq_mul] at hS
  have hc:(F.card:ℝ)*δ≤1:=by
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hS,hlog]
  have hh':(F.card:ℝ)*δ≤(h:ℝ)*δ:=by linarith
  exact_mod_cast (mul_le_mul_iff_left₀ hδ).mp hh'

end Erdos1189
