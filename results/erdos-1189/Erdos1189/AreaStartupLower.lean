module
public import Erdos1189.AreaStartupPoolBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- A whole true greedy prefix, with binary/ternary startup and binary
padding, contributes its genuine area less a uniform logarithmic
per-row loss. This theorem counts distinct original modulus sets. -/
theorem area_startup_lower {b r k:ℕ} (hb:0<b) (hb2:k≤(b+1)^2)
    (U:Finset AreaSegment) (q:AreaSegment)
    (hU:∀ a,a∈U↔areaKey a<areaKey q)
    (hk:2+3*b+(∑ i:Fin U.card,(areaPrefixPrimes U i-1))+r=k) :
    0<enumeratedI k ∧
      primeArea (areaPrefixCost U U.card)-k*(1+Real.log (k:ℝ)+Real.log (2*(k:ℝ)))≤
        Real.log (enumeratedI k:ℝ) := by
  classical
  let p:=areaStartupSequence b U r
  let m:=b+(b+(U.card+r))
  have hp:=areaStartupSequence_prime b U r
  have hcost:(∑ i:Fin m,(p i-1))=k-2:=by
    unfold p m
    rw [areaStartupSequence_cost]
    omega
  have hbPool:=areaStartupPoolBound hb hb2 U (r:=r) (k:=k)
    (show (∑ i:Fin m,(p i-1))≤k by rw [hcost];omega)
  let H (i:Fin m):= (primeOrderMultiplier p i).divisors.card
  let M (i:Fin m):= p i-1
  have hC (i:Fin m):0<(H i).choose (M i):=Nat.choose_pos (hbPool i)
  have hprod:0<(∏ i:Fin m,(H i).choose (M i)):=prod_pos (fun i _=>hC i)
  have hCount:=prime_order_area_count p hp (areaStartupSequence_odd hb U r)
  rw [hcost,show 2+(k-2)=k by omega] at hCount
  change (∏ i:Fin m,(H i).choose (M i))≤enumeratedI k at hCount
  refine ⟨hprod.trans_le hCount,?_⟩
  have hLn:=Real.log_le_log (show 0<((∏ i:Fin m,(H i).choose (M i)):ℝ) by exact_mod_cast hprod)
    (show ((∏ i:Fin m,(H i).choose (M i)):ℝ)≤(enumeratedI k:ℝ) by exact_mod_cast hCount)
  rw [Real.log_prod (fun i _=>by exact_mod_cast (hC i).ne')] at hLn
  let J:(Fin U.card)↪Fin m:=⟨areaStartupGreedyIndex,fun i j he=>Fin.ext (by
    have h:=congrArg Fin.val he
    simp only [areaStartupGreedyIndex,Fin.val_natAdd,Fin.val_castAdd] at h
    omega)⟩
  have hRestrict:(∑ i:Fin U.card,Real.log ((H (J i)).choose (M (J i)):ℝ))≤
      ∑ i:Fin m,Real.log ((H i).choose (M i):ℝ):=by
    rw [←sum_map (univ:Finset (Fin U.card)) J (fun i=>Real.log ((H i).choose (M i):ℝ))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Real.log_natCast_nonneg _)
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have hUL:U.card≤k:=by
    have hh:(∑ _:Fin U.card,(1:ℕ))≤∑ i:Fin U.card,(areaPrefixPrimes U i-1):=by
      apply sum_le_sum
      intro i _
      have h5:=areaStartupGreedy_primes i
      omega
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    change U.card≤∑ i:Fin U.card,(areaPrefixPrimes U i-1) at hh
    omega
  have hPoint (i:Fin U.card) :
      areaSegmentCost (areaPrefixOrder U i).val*areaPrefixGain U i.val-
        areaSegmentCost (areaPrefixOrder U i).val*(Real.log (k:ℝ)+Real.log (2*(k:ℝ)))
        ≤Real.log ((H (J i)).choose (M (J i)):ℝ) := by
    have h5:=areaStartupGreedy_primes i
    have hMi:M (J i)=areaPrefixPrimes U i-1:=by
      exact congrArg (fun n:ℕ=>n-1) (areaStartupGreedy_prime (b:=b) (r:=r) i)
    have hm0:0<M (J i):=by rw [hMi];omega
    have hmK:M (J i)≤k:=by
      have hh:=single_le_sum (f:=fun i=>p i-1) (fun _ _=>Nat.zero_le _) (mem_univ (J i))
      change M (J i)≤_ at hh
      rw [hcost] at hh
      omega
    have hLev: (areaPrefixOrder U i).val.val.2≤k:=by
      have hh:primeOrderCount (areaPrefixPrimes U) i.val (areaPrefixPrimes U i) ≤ i.val := by
        unfold primeOrderCount primeOrderPrefix
        have hsub:(univ.filter (fun j:Fin U.card=>j.val < i.val∧areaPrefixPrimes U j=areaPrefixPrimes U i))⊆
            (univ.filter (fun j:Fin U.card=>j.val < i.val)):=by
          intro j hj;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.1⟩
        have hh:=card_le_card hsub
        have he: (univ.filter (fun j:Fin U.card=>j.val < i.val)).card=i.val:=by
          let e:Fin i.val↪Fin U.card:=Fin.castLEEmb i.isLt.le
          have he:(univ:Finset (Fin i.val)).map e=
              univ.filter (fun j:Fin U.card=>j.val < i.val):=by
            ext j
            simp only [mem_map,mem_filter,mem_univ,true_and]
            constructor
            · rintro ⟨a,rfl⟩;exact a.isLt
            · intro hj;exact ⟨⟨j.val,hj⟩,Fin.ext rfl⟩
          rw [←he,card_map,card_univ,Fintype.card_fin]
        rw [he] at hh
        exact hh
      have he:=areaPrefixPrimes_level U q hU i
      omega
    have hLev0:0<((areaPrefixOrder U i).val.val.2:ℝ):=by
      exact_mod_cast (areaPrefixOrder U i).val.property.2.2
    have hlogLev := Real.log_le_log hLev0 (by exact_mod_cast hLev : ((areaPrefixOrder U i).val.val.2:ℝ)≤k)
    have hH:=areaStartupGreedy_multiplier_log (r:=r) hb U q hU i
    change Real.log (H (J i):ℝ)=_ at hH
    have hlogH:areaPrefixGain U i.val-Real.log (k:ℝ)≤Real.log (H (J i):ℝ):=by
      have hA:0≤Real.log ((b:ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) b])
      linarith
    have hlogM:Real.log (2*(M (J i):ℝ))≤Real.log (2*(k:ℝ)):=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hmK) (by norm_num))
    have hh:=log_choose_area_lower (H (J i)) (M (J i)) hm0 (hbPool (J i))
    have hMC: (M (J i):ℝ)=areaSegmentCost (areaPrefixOrder U i).val:=by
      rw [hMi,Nat.cast_sub (show 1≤areaPrefixPrimes U i by omega),Nat.cast_one]
      rfl
    rw [←hMC]
    have hB:=mul_le_mul_of_nonneg_left (show areaPrefixGain U i.val-
      (Real.log (k:ℝ)+Real.log (2*(k:ℝ)))≤Real.log (H (J i):ℝ)-Real.log (2*(M (J i):ℝ))
      by linarith) (show 0≤(M (J i):ℝ) by positivity)
    have hEq:(M (J i):ℝ)*areaPrefixGain U i.val-(M (J i):ℝ)*(Real.log (k:ℝ)+Real.log (2*(k:ℝ)))=
        (M (J i):ℝ)*(areaPrefixGain U i.val-(Real.log (k:ℝ)+Real.log (2*(k:ℝ)))):=by ring
    rw [hEq]
    exact hB.trans hh
  have hSum:=sum_le_sum (s:=(univ:Finset (Fin U.card))) (fun i _=>hPoint i)
  rw [sum_sub_distrib,←sum_mul] at hSum
  have hCA:(∑ i:Fin U.card,areaSegmentCost (areaPrefixOrder U i).val)=areaPrefixCost U U.card := by
    unfold areaPrefixCost
    rw [areaPrefixSlice_full,←Finset.sum_attach U (fun q=>areaSegmentCost q),←Finset.univ_eq_attach U]
    exact Fintype.sum_equiv (areaPrefixOrder U) _ _ (fun _=>rfl)
  rw [hCA] at hSum
  have hRect:=areaPrefixRectangles_bound U q hU U.card le_rfl
  have he:(univ.filter (fun i:Fin U.card=>i.val < U.card))=univ:=by ext i;simp
  rw [he] at hRect
  have hCU:areaPrefixCost U U.card≤(k:ℝ):=by
    rw [areaPrefixCost_full]
    exact_mod_cast (show (∑ i:Fin U.card,(areaPrefixPrimes U i-1))≤k by omega)
  have hlog0:0≤Real.log (k:ℝ)+Real.log (2*(k:ℝ)):=add_nonneg (Real.log_nonneg hk1)
    (Real.log_nonneg (by linarith))
  have hErr:=mul_le_mul_of_nonneg_right hCU (show 0≤1+Real.log (k:ℝ)+Real.log (2*(k:ℝ)) by linarith)
  linarith [hLn,hRestrict,hSum,hRect,hErr]

end Erdos1189
