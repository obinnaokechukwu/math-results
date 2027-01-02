module
public import Erdos1189.AreaStartupSequence
public import Erdos1189.AreaMultiplierCount
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Finset

/-- The count of earlier occurrences at the current prime is exactly
its actual prime-power level minus one. -/
theorem areaPrefixPrimes_level (U:Finset AreaSegment) (q:AreaSegment)
    (hU:∀ r,r∈U↔areaKey r<areaKey q) (i:Fin U.card) :
    primeOrderCount (areaPrefixPrimes U) i.val (areaPrefixPrimes U i)+1=
      (areaPrefixOrder U i).val.val.2 := by
  classical
  let a:AreaSegment:=(areaPrefixOrder U i).val
  let R:=primeOrderPrefix (areaPrefixPrimes U) i.val (areaPrefixPrimes U i)
  let f:Fin U.card→ℕ:=fun j=>(areaPrefixOrder U j).val.val.2
  have hsub:R.image f=Icc 1 (a.val.2-1):=by
    ext l
    constructor
    · intro hl
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hl
      have hh:= (mem_filter.mp hj).2
      have hji : j < i :=hh.1
      have hp:((areaPrefixOrder U j).val).val.1=a.val.1:=hh.2
      have hjpos:0<f j:=(areaPrefixOrder U j).val.property.2.2
      have hlt:f j < a.val.2 :=by
        by_contra! hn
        rcases lt_or_eq_of_le hn with hgt|he
        · have hs:=area_same_prime_slope hp.symm hgt
          have hkey:=areaPrefixOrder_strict U hji
          have hs':areaSlope a≤areaSlope (areaPrefixOrder U j).val:=areaKey_le_slope hkey.le
          linarith
        · have hpair:(areaPrefixOrder U j).val=a:=Subtype.ext (Prod.ext hp he.symm)
          have hh: j=i:=(areaPrefixOrder U).injective (Subtype.ext hpair)
          exact (ne_of_lt hji) hh
      exact mem_Icc.mpr ⟨hjpos,by omega⟩
    · intro hl
      obtain ⟨h1,h2⟩:=mem_Icc.mp hl
      let r:AreaSegment:=⟨(a.val.1,l),a.property.1,a.property.2.1,h1⟩
      have hlt:l < a.val.2 :=by
        have hh:=a.property.2.2
        omega
      obtain ⟨j,hji,hj⟩:=areaPrefixOrder_lower_level U q hU i r rfl hlt
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hji,?_⟩,?_⟩
      · change (areaPrefixOrder U j).val.val.1=a.val.1
        rw [hj]
      · change (areaPrefixOrder U j).val.val.2=l
        rw [hj]
  have hinj:Set.InjOn f (↑R : Set (Fin U.card)):=by
    intro j hj l hl he
    have hpj:= (mem_filter.mp hj).2.2
    have hpl:= (mem_filter.mp hl).2.2
    apply (areaPrefixOrder U).injective
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (hpj.trans hpl.symm) he
  have hc:=congrArg Finset.card hsub
  rw [card_image_of_injOn hinj,Nat.card_Icc] at hc
  change R.card+1=a.val.2
  have hh:=a.property.2.2
  omega

/-- Every greedy prefix rise is the logarithm of the actual divisor
count of the prefix prime product. -/
theorem areaPrefixGain_divisors (U:Finset AreaSegment) (q:AreaSegment)
    (hU:∀ r,r∈U↔areaKey r<areaKey q) (n:ℕ) (hn:n≤U.card) :
    Real.log ((primeOrderProduct (areaPrefixPrimes U) n).divisors.card:ℝ)=areaPrefixGain U n := by
  have hp:∀ i,(areaPrefixPrimes U i).Prime:=fun i=>(areaPrefixOrder U i).val.property.1
  induction n with
  | zero=>
    have he:areaPrefixSlice U 0=∅:=by ext r;simp [areaPrefixSlice_mem]
    simp [primeOrderProduct,areaPrefixGain,he]
  | succ n ih=>
    let i:Fin U.card:=⟨n,by omega⟩
    change Real.log ((primeOrderProduct (areaPrefixPrimes U) (i.val+1)).divisors.card:ℝ)=
      areaPrefixGain U (i.val+1)
    rw [primeOrderProduct_log_succ _ hp i,areaPrefixGain_succ]
    change Real.log ((primeOrderProduct (areaPrefixPrimes U) n).divisors.card:ℝ)+_ =_
    rw [ih (by omega),areaPrefixPrimes_level U q hU i]
    rfl

end Erdos1189
