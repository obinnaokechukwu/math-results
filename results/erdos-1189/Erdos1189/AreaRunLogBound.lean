module
public import Erdos1189.AreaGroupRun
public import Erdos1189.PackingLemma
public import Erdos1189.AreaGroupCost
public import Erdos1189.AreaGroupIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset MeasureTheory intervalIntegral

noncomputable def areaRunError (k L:ℕ) : ℝ :=
  1+Real.log (k:ℝ)+2*Real.log ((k:ℝ)+1)+
    (L:ℝ)*(Real.log (2*Real.exp 1)+1+Real.log 2)

noncomputable def areaRunLog (N L:ℕ) (U:Finset (Digit N)) :
    List (AreaGroupStep N)→Finset ℕ→ℝ
  | [],R => (R.card:ℝ)*Real.log (N.divisors.card:ℝ)
  | (V,W)::steps,R => (W.card:ℝ)*Real.log ((shortModuli N U V L).card:ℝ)+
      areaRunLog N L (U\V) steps R

theorem areaWeight_processed (N:ℕ) (U V:Finset (Digit N)) (hV:V⊆U) :
    packWeight (areaDigitWeight N) (univ\(U\V))=
      packWeight (areaDigitWeight N) (univ\U)+packWeight (areaDigitWeight N) V := by
  classical
  have he:univ\(U\V)=(univ\U)∪V:=by
    ext i
    simp only [mem_sdiff,mem_univ,true_and,mem_union]
    constructor
    · intro h
      by_cases hi:i∈U
      · exact Or.inr (by by_contra hn;exact h ⟨hi,hn⟩)
      · exact Or.inl hi
    · rintro (h|h)
      · exact fun hh=>h hh.1
      · exact fun hh=>hh.2 h
  rw [he,packWeight,packWeight,packWeight,sum_union]
  exact disjoint_left.mpr (fun i hi hv=>(mem_sdiff.mp hi).2 (hV hv))

theorem areaDivisors_log_bound (N k:ℕ) (hN:N≠0) (hk:1≤k)
    (hD:Fintype.card (Digit N)≤k) (hP:∀ p∈N.primeFactors,p≤k) :
    Real.log (N.divisors.card:ℝ)≤
      areaHeight (packWeight (areaDigitWeight N) univ)+1+Real.log (k:ℝ)+2*Real.log ((k:ℝ)+1) := by
  classical
  have hM : (univ:Finset (Digit N)).image (digitAlphabet N)⊆N.primeFactors:=by
    intro p hp
    obtain ⟨i,_,rfl⟩:=mem_image.mp hp
    exact (mem_digitLocations N i.val.1 i.val.2).mp i.property |>.1
  have hR:=prefix_fiber_count N univ N.primeFactors hM N.divisors
    (fun n hn=>(Nat.pos_of_mem_divisors hn).ne') (fun n hn m hm h=>by
      apply modulusSupport_injective_divisors hN (Nat.pos_of_mem_divisors hn).ne'
        (Nat.pos_of_mem_divisors hm).ne' (Nat.dvd_of_mem_divisors hn) (Nat.dvd_of_mem_divisors hm)
      simpa only [univ_inter] using h)
  have hC:0≤packWeight (areaDigitWeight N) univ:=sum_nonneg (fun i _=>areaDigitWeight_nonneg N i)
  have hB:=area_packing_numeric N k hk hD hP univ _ hC le_rfl
  have hR' : (N.divisors.card:ℝ)≤
      ∏ p∈N.primeFactors,(((digitFiber (univ:Finset (Digit N)) p).card:ℝ)+1) := by
    exact_mod_cast hR
  have hPos:0<(N.divisors.card:ℝ):=by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hN⟩)
  have hh:=Real.log_le_log hPos (hR'.trans hB)
  rw [Real.log_exp] at hh
  exact hh

/-- Integrate the actual logarithmic choices of all recorded groups,
followed by the untouched rows. This is the true recursive row class
sequence, not an assumed sorting of individual digits. -/
theorem AreaGroupRun.integrated_log {N L:ℕ} {U:Finset (Digit N)} {A:Finset ℕ}
    {steps:List (AreaGroupStep N)} {remaining:Finset ℕ}
    (h:AreaGroupRun N L U A steps remaining) (k:ℕ) (hk:1≤k) (hN:N≠0)
    (hD:Fintype.card (Digit N)≤k) (hP:∀ p∈N.primeFactors,p≤k) (hL:0<L)
    (hLarge:∀ i∈U,5≤digitAlphabet N i)
    (hValid:∀ r∈A,2≤r∧r∣N) :
    let s:=packWeight (areaDigitWeight N) (univ\U)
    areaRunLog N L U steps remaining≤
      (∫ t in s..s+(A.card:ℝ),areaHeight t)+(A.card:ℝ)*areaRunError k L := by
  induction h with
  | done A=>
    dsimp only
    rw [areaRunLog,sdiff_empty]
    have hDv:=areaDivisors_log_bound N k hN hk hD hP
    let s:=packWeight (areaDigitWeight N) univ
    let b:=1+Real.log (k:ℝ)+2*Real.log ((k:ℝ)+1)
    have hErr:b≤areaRunError k L:=by
      unfold b areaRunError
      have hLog:0≤Real.log (2*Real.exp 1):=Real.log_nonneg (by
        have hh:=Real.exp_lt_exp.mpr (by norm_num:(0:ℝ)<1)
        rw [Real.exp_zero] at hh
        linarith)
      have h2:=Real.log_nonneg (by norm_num:(1:ℝ)≤2)
      have hh:0≤(L:ℝ)*(Real.log (2*Real.exp 1)+1+Real.log 2):=mul_nonneg (by positivity) (by linarith)
      linarith
    have hv:Real.log (N.divisors.card:ℝ)≤areaHeight s+b:=by linarith [hDv]
    have hA:=area_remainder_integral s (s+(A.card:ℝ)) (Real.log (N.divisors.card:ℝ)) b (by linarith [Nat.cast_nonneg (α:=ℝ) A.card]) hv
    rw [add_sub_cancel_left] at hA
    exact hA.trans (add_le_add_right (mul_le_mul_of_nonneg_left hErr (Nat.cast_nonneg (α:=ℝ) A.card)) _)
  | @step U V A W tail remaining hV hSub hW hCost hTail ih=>
    dsimp only
    rw [areaRunLog]
    let s:=packWeight (areaDigitWeight N) (univ\U)
    let m:ℝ:=W.card
    have hVlarge:∀ i∈V,5≤digitAlphabet N i:=fun i hi=>hLarge i (hSub hi)
    have hm:packWeight (areaDigitWeight N) V=m:=by
      rw [areaGroupCost_eq N V hVlarge,←hCost]
    have hm0:0<m:=by
      obtain ⟨i,hi⟩:=hV
      have h1:0<twoDigitCost (digitAlphabet N) V:=by
        have h5:=hVlarge i hi
        unfold twoDigitCost
        have hh:digitAlphabet N i-2≤∑ x∈V,(digitAlphabet N x-2):=
          single_le_sum (fun x _=>Nat.zero_le (digitAlphabet N x-2)) hi
        omega
      change 0 < (W.card:ℝ)
      exact_mod_cast (show 0<W.card by omega)
    have hWA:W⊆A:=hW.trans (filter_subset _ _)
    have hShort: (shortModuli N U V L).Nonempty:=by
      obtain ⟨r,hr⟩:=card_pos.mp (show 0<W.card by exact_mod_cast (show 0<(W.card:ℝ) from hm0))
      have hR:=mem_filter.mp (hW hr)
      have hVld:=hValid r hR.1
      have hrN:r≤N:=Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hVld.2
      exact ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨hVld.1,hrN⟩,hVld.2,hR.2.1,hR.2.2.1,hR.2.2.2⟩⟩
    let b:=1+Real.log (k:ℝ)+2*Real.log ((k:ℝ)+1)+(L:ℝ)*Real.log (2*Real.exp 1)
    have hpoint (t:ℝ) (ht:0<t) (ht1:t≤1) :
        Real.log ((shortModuli N U V L).card:ℝ)≤areaHeight (s+t*m)+b+(L:ℝ)*Real.log (2/t) := by
      have hh:=pack_lemma_moduli N k hN hk hD hP U V hSub hV hLarge L hL hShort t ht ht1
      rw [hm] at hh
      have he:4*Real.exp 1/t=(2*Real.exp 1)*(2/t):=by ring
      rw [he,Real.log_mul (by positivity) (by positivity)] at hh
      unfold b s
      linarith
    have hInt:=area_group_integral s m (Real.log ((shortModuli N U V L).card:ℝ)) b (L:ℝ) hm0 hpoint
    have hErr:b+(L:ℝ)*(1+Real.log 2)=areaRunError k L:=by unfold b areaRunError;ring
    rw [hErr] at hInt
    have hNext:=ih (fun i hi=>hLarge i (mem_sdiff.mp hi).1)
      (fun r hr=>hValid r (mem_sdiff.mp hr).1)
    rw [areaWeight_processed N U V hSub,hm] at hNext
    have hc:((A\W).card:ℝ)+m=(A.card:ℝ):=by
      have hh:=card_sdiff_add_card_eq_card hWA
      change ((A\W).card:ℝ)+(W.card:ℝ)=(A.card:ℝ)
      exact_mod_cast hh
    have hE:s+m+((A\W).card:ℝ)=s+(A.card:ℝ):=by linarith
    change m*Real.log ((shortModuli N U V L).card:ℝ)+areaRunLog N L (U\V) tail remaining≤_
    change areaRunLog N L (U\V) tail remaining ≤
      (∫ t in (s+m)..(s+m+((A\W).card:ℝ)),areaHeight t)+
        ((A\W).card:ℝ)*areaRunError k L at hNext
    rw [hE] at hNext
    have hJoin:=intervalIntegral.integral_add_adjacent_intervals
      (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume s (s+m))
      (areaHeight_mono.intervalIntegrable : IntervalIntegrable areaHeight volume (s+m) (s+(A.card:ℝ)))
    have hprod: m*areaRunError k L+((A\W).card:ℝ)*areaRunError k L=(A.card:ℝ)*areaRunError k L:=by
      rw [←add_mul,add_comm m,hc]
    linarith

end Erdos1189
