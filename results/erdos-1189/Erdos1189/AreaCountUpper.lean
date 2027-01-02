module
public import Erdos1189.AreaClassRoster
public import Erdos1189.AreaOverhead
public import Erdos1189.IntegerPolynomialCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

def areaInitialDigits (N:ℕ) : Finset (Digit N) :=
  univ.filter (fun i=>5≤digitAlphabet N i)

theorem areaInitialWeight_zero (N:ℕ) :
    packWeight (areaDigitWeight N) (univ\areaInitialDigits N)=0 := by
  apply sum_eq_zero
  intro i hi
  have hn:i∉areaInitialDigits N:=(mem_sdiff.mp hi).2
  have hh:¬5≤digitAlphabet N i:=by
    intro h
    exact hn (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [areaDigitWeight,ite_eq_right hh]

/-- Exact finite upper bound: count only genuinely realized period and
ordered-group codes. Each code's actual compatible modulus sets are
bounded by the integrated logarithmic class product. The overhead
counts the period and grouping, not any residue assignments. -/
theorem area_count_upper (k:ℕ) (hk:1≤k) :
    (enumeratedI k:ℝ)≤Real.exp (primeArea (k:ℝ)+
      (k:ℝ)*areaRunError k (Nat.clog 2 (2*k))+
      2*((k:ℝ)+1)*Real.log ((k:ℝ)+1)) := by
  classical
  let I:=irreducibleRoster k
  let L:=Nat.clog 2 (2*k)
  have hL:0<L:=Nat.clog_pos (by decide) (by omega)
  have hI (S:I):Irreducible S.val∧S.val.card=k:=(irreducibleRoster_spec k _).mp S.property
  have hRunExists (S:I) : ∃ steps rem,AreaGroupRun (commonPeriod S.val) L
      (areaInitialDigits (commonPeriod S.val)) S.val steps rem := by
    have h:=area_group_run_exists S.val (hI S).1
    rw [(hI S).2] at h
    exact h
  let steps (S:I):List (AreaGroupStep (commonPeriod S.val)):=Classical.choose (hRunExists S)
  let remaining (S:I):Finset ℕ:=Classical.choose (Classical.choose_spec (hRunExists S))
  have hRun (S:I) : AreaGroupRun (commonPeriod S.val) L
      (areaInitialDigits (commonPeriod S.val)) S.val (steps S) (remaining S) :=
    Classical.choose_spec (Classical.choose_spec (hRunExists S))
  let f:I→Σ N:ℕ,List (Finset (Digit N)):=fun S=>⟨commonPeriod S.val,(steps S).map Prod.fst⟩
  let F:=univ.image f
  let C:(Σ N:ℕ,List (Finset (Digit N)))→Finset (Finset ℕ):=fun key=>
    areaClassRoster key.1 L (areaInitialDigits key.1) k key.2
  have hF:F⊆areaOverheadRoster k:=by
    intro key hkey
    obtain ⟨S,_,rfl⟩:=mem_image.mp hkey
    exact AreaGroupRun.mem_overheadRoster S.val (hI S).1 k (hI S).2 L _ _ _ (hRun S)
  have hClasses:I⊆F.biUnion C:=by
    intro S hS
    let x:I:=⟨S,hS⟩
    refine mem_biUnion.mpr ⟨f x,mem_image_of_mem _ (mem_univ _),?_⟩
    have hN:commonPeriod S≠0:=(period_pos (hI x).1.1.1).ne'
    have hValid:∀ r∈S,2≤r∧r∣commonPeriod S:=fun r hr=>
      ⟨(hI x).1.1.1 r hr,modulus_dvd_period hr⟩
    have h:= (hRun x).mem_classRoster hN hValid
    change S∈areaClassRoster (commonPeriod S) L (areaInitialDigits (commonPeriod S)) S.card (steps x |>.map Prod.fst) at h
    rw [(hI x).2] at h
    exact h
  let E:=Real.exp (primeArea (k:ℝ)+(k:ℝ)*areaRunError k L)
  have hBound (key:Σ N:ℕ,List (Finset (Digit N))) (hkey:key∈F) :
      ((C key).card:ℝ)≤E := by
    obtain ⟨S,_,rfl⟩:=mem_image.mp hkey
    let N:=commonPeriod S.val
    let U:=areaInitialDigits N
    let B:=areaClassBound N L U k ((steps S).map Prod.fst)
    have hN:N≠0:=(period_pos (hI S).1.1.1).ne'
    have hCost:=irreducible_primePowerCost S.val (hI S).1
    have hCost' : primePowerCost N≤k-1:=by
      rw [(hI S).2] at hCost
      change 1+primePowerCost N≤k at hCost
      omega
    have hD:Fintype.card (Digit N)≤k:=(digit_card_le_cost N).trans (hCost'.trans (Nat.sub_le k 1))
    have hP:∀ p∈N.primeFactors,p≤k:=by
      intro p hp
      by_contra! hh
      have hz: N.factorization p=0:=(factorization_bounds_cost N k hCost' p).2 hh
      exact (Finsupp.mem_support_iff.mp hp) hz
    have hValid:∀ r∈S.val,2≤r∧r∣N:=fun r hr=>⟨(hI S).1.1.1 r hr,modulus_dvd_period hr⟩
    have hLarge:∀ i∈U,5≤digitAlphabet N i:=fun i hi=>(mem_filter.mp hi).2
    obtain ⟨hPos,hLog⟩:=(hRun S).classBound_log hN hValid
    have hArea:=(hRun S).integrated_log k hk hN hD hP hL hLarge hValid
    change _≤(∫ t in packWeight (areaDigitWeight N) (univ\U)..
      packWeight (areaDigitWeight N) (univ\U)+(S.val.card:ℝ),areaHeight t)+
      (S.val.card:ℝ)*areaRunError k L at hArea
    rw [areaInitialWeight_zero N,zero_add,(hI S).2,←primeArea] at hArea
    rw [(hI S).2] at hPos hLog
    have hB:(B:ℝ)≤E:=by
      have hh:=Real.exp_le_exp.mpr (hLog.trans_le hArea)
      rw [Real.exp_log (show 0<(B:ℝ) by exact_mod_cast hPos)] at hh
      exact hh
    have hCard:(C (f S)).card≤B:=areaClassRoster_card_le N L U k _
    exact (show ((C (f S)).card:ℝ)≤(B:ℝ) by exact_mod_cast hCard).trans hB
  have hCountNat:I.card≤∑ key∈F,(C key).card :=
    (card_le_card hClasses).trans card_biUnion_le
  have hCount:(I.card:ℝ)≤∑ key∈F,((C key).card:ℝ):=by exact_mod_cast hCountNat
  calc
    (enumeratedI k:ℝ) = (I.card:ℝ) := rfl
    _ ≤ ∑ key∈F,((C key).card:ℝ) := hCount
    _ ≤ ∑ key∈F,E := sum_le_sum hBound
    _ = (F.card:ℝ)*E := by simp [nsmul_eq_mul]
    _ ≤ Real.exp (2*((k:ℝ)+1)*Real.log ((k:ℝ)+1))*E :=
      mul_le_mul_of_nonneg_right ((show (F.card:ℝ)≤((areaOverheadRoster k).card:ℝ)
        by exact_mod_cast card_le_card hF).trans (areaOverheadRoster_exp_bound k)) (by positivity)
    _ = _ := by unfold E;rw [←Real.exp_add];congr 1;ring

end Erdos1189
