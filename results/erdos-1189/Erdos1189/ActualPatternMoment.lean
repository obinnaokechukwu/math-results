module
public import Erdos1189.PatternPrimeRosters
public import Erdos1189.ExceptionalMoment

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Fix a genuine large prime tuple J and an arbitrary retained
pattern row roster. The rows in the conditional moment have exactly
that large part, so their small-slot array and original type/copy tag
together determine the entire row. -/
theorem actual_pattern_moment {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ}
    (T:Finset (ConstructionPattern Q w)) (J:Finset (ConstructionPrime I Q))
    (p:ConstructionPrime I Q → ℕ)
    (a:ConstructionPattern Q w → Word p)
    (h m:ℕ) (hcard:∀ r∈T,r.1.val.card≤h)
    (μ:∀ q,Fin (p q) → ℝ)
    (hm:∀ q z,0≤μ q z) (ht:∀ q,∑ z:Fin (p q),μ q z=1)
    (v:ConstructionPrime I Q → ℝ) (hv:∀ q,0≤v q)
    (hval:∀ q z,μ q z≤v q) :
    let R:=↥(T.filter fun r=>patternLargePrimeSet r=J)
    (∑ z:Word p,finiteProductMass μ z*
      matchingPatternCount (fun r:R=>patternSmallPrimeSet r.val) (fun r=>a r.val) z^m)≤
      (Fintype.card (Σ A:ConstructionType large u x,Fin (w A)):ℝ)^m*
        (((m*h+1:ℕ):ℝ)+(1+∑ q,v q))^(m*h) := by
  let R:=↥(T.filter fun r=>patternLargePrimeSet r=J)
  let E:R → Finset (ConstructionPrime I Q):=fun r=>patternSmallPrimeSet r.val
  have hc (r:R):(E r).card≤h:=by
    have hr: r.val∈T:=(Finset.mem_filter.mp r.property).1
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans ((patternPrimeSet_card r.val).trans_le (hcard _ hr))
  let slot:R → Fin h → Option (ConstructionPrime I Q):=fun r=>paddedPrimeSlots (E r) h (hc r)
  let tag:R → (Σ A:ConstructionType large u x,Fin (w A)):=fun r=>constructionPatternTag r.val
  have hslot:∀ r q,q∈E r↔∃ i,slot r i=some q:=
    fun r q=>paddedPrimeSlots_iff (E r) h (hc r) q
  have hinj:Function.Injective (fun r:R=>(tag r,slot r)):=by
    intro r r' he
    apply Subtype.ext
    have ht':tag r=tag r':=congrArg Prod.fst he
    have hs':slot r=slot r':=congrArg Prod.snd he
    have hE:E r=E r' := by
      ext q
      rw [hslot,hslot,hs']
    have hJ1:patternLargePrimeSet r.val=J:=(Finset.mem_filter.mp r.property).2
    have hJ2:patternLargePrimeSet r'.val=J:=(Finset.mem_filter.mp r'.property).2
    apply constructionPattern_tag_set_injective _ _ ht'
    rw [patternPrimeSet_split r.val,patternPrimeSet_split r'.val,hJ1,hJ2]
    exact congrArg (fun S=>S∪J) hE
  have hm1:=patternMoment_bound (fun r:R=>E r) (fun r=>a r.val) μ ht hm v hval m
  exact hm1.trans (physical_moment_count slot tag E hslot hinj v hv)

end Erdos1189
