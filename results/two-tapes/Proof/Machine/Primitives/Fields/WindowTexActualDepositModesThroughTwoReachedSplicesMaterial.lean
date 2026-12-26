module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Two actual reached splice prefixes preserve the original measured
deposit clocks and separate the two appended, disjoint state ranges.
No independently chosen phase output is used; post rows are the
literal configurations of the actual measured newer bank. -/
theorem texActualDepositModesThroughTwoReachedSplicesMaterial {n m l a b : Nat}
    (R : Nat→Configuration n a b) (Q : Nat→Configuration (n+m) a b)
    (Full : Nat→Configuration (n+m+l) a b)
    (base depAt width cut middle total : Nat) (B0 : Int)
    (size : n=base+13)
    (beforeCut : depAt+width≤cut) (beforeMid : cut≤middle)
    (rawBefore : ∀ t≤depAt,(R t).state.val<base ∨
      (base+4≤(R t).state.val ∧ (R t).state.val<base+13))
    (rawRows : ∀ i<width,(R (depAt+i)).headB=B0+Int.ofNat i ∧
      (R (depAt+i+1)).state.val=(if i+1=width then base+1 else base))
    (rawAfter : ∀ t,depAt+width<t→base+2≤(R t).state.val ∧ (R t).state.val<base+4)
    (preArith : ∀ t≤cut,Q t=phaseSpliceOldCfg m (R t))
    (postArith : ∀ t,cut<t→t≤middle→n≤(Q t).state.val)
    (preAlloc : ∀ t≤middle,Full t=phaseSpliceOldCfg l (Q t))
    (postAlloc : ∀ t,middle<t→t≤total→n+m≤(Full t).state.val) :
    (∀ t≤depAt,(Full t).state.val<base ∨
      (base+4≤(Full t).state.val ∧ (Full t).state.val<base+13)) ∧
    (∀ i<width,(Full (depAt+i)).headB=B0+Int.ofNat i ∧
      (Full (depAt+i+1)).state.val=(if i+1=width then base+1 else base)) ∧
    (∀ t,depAt+width<t→t≤total→
      (base+2≤(Full t).state.val ∧ (Full t).state.val<base+4) ∨ base+13≤(Full t).state.val) := by
  have old (t : Nat) (ht : t≤cut) : Full t=phaseSpliceOldCfg l (phaseSpliceOldCfg m (R t)) := by
    rw [preAlloc t (ht.trans beforeMid),preArith t ht]
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [old t (by omega)]
    exact rawBefore t ht
  · intro i hi
    rw [old (depAt+i) (by omega),old (depAt+i+1) (by omega)]
    exact rawRows i hi
  · intro t low high
    by_cases early : t≤cut
    · rw [old t early]
      exact Or.inl (rawAfter t low)
    · by_cases arith : t≤middle
      · rw [preAlloc t arith]
        right
        change base+13≤(Q t).state.val
        rw [←size]
        exact postArith t (Nat.lt_of_not_ge early) arith
      · right
        have bound:=postAlloc t (Nat.lt_of_not_ge arith) high
        omega

end TwoTapes.Physical.Preparation
