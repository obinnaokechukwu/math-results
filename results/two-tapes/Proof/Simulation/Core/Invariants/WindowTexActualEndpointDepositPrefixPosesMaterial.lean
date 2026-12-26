module
public import WindowTexOriginalDirectEndpointDepositMeasured
public import WindowTexOriginalDirectRawDepositPrefixPoses

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All paid positions in the literal endpoint-observed protected nested
deposit. The raw source-driven prefix trace is transported through the
exact A endpoint view and three fixed B field lifts, not assumed. -/
theorem texActualEndpointDepositPrefixPosesMaterial {p b h : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (seed : Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b))
    (S C : Int) (m : Nat) (entry : seed.state=0)
    (atA : seed.headA=S) (atB : seed.headB=C)
    (chart : ∀ i≤4*m,texOriginalDirectEndpointBit (seed.tapeA (S+Int.ofNat i))=
      (if i=4*m then (1 : Fin 2) else 0))
    (ownsA ownsB writeRecords : Int → Prop)
    (grantA : ∀ i≤4*m,ownsA (S+Int.ofNat i))
    (grantB : ∀ i≤4*m,ownsB (C+Int.ofNat i) ∧ writeRecords (C+Int.ofNat i)) :
    let R := run (texOriginalDirectEndpointDepositTable (h:=h) hp hd hh hr) seed
    let n := 4*m+1
    ∀ t≤n,(R t).headA=S+Int.ofNat (min t (n-1)) ∧
      (R t).headB=C+Int.ofNat (min t (n-1)) := by
  intro R n
  let x := texOriginalDirectDepositCfgView hp seed
  let project := fun c : Configuration 2 (2*(p*h)) (TexOriginalSharedFrameB p b) =>
    packedBFieldProject hd (packedBFieldProject hh (packedBFieldProject hr c))
  let raw := project x
  have atlas (i : Nat) (hi : i≤4*m) :
      stationaryTaggedSlotLast (raw.tapeA (S+Int.ofNat i))=(if i=4*m then (1 : Fin 2) else 0) :=
    (texOriginalDirectDepositAViewFields hp (seed.tapeA (S+Int.ofNat i))).2.trans (chart i hi)
  have rawPos := texOriginalDirectRawDepositPrefixPoses hp raw S C m entry atA atB atlas
    ownsA ownsB writeRecords grantA grantB
  intro t cap
  have viewEq : texOriginalDirectDepositCfgView hp (R t)=
      run (texOriginalSharedNestedDepositTable (h:=h) hp hd hh hr) x t :=
    (texOriginalDirectEndpointDepositRun hp hd hh hr seed t).1
  have packedEq : project (run (texOriginalSharedNestedDepositTable (h:=h) hp hd hh hr) x t)=
      run (stationaryNestedDepositTable hp) raw t :=
    (texOriginalSharedNestedDepositRun hp hd hh hr x t).1
  have both : project (texOriginalDirectDepositCfgView hp (R t))=
      run (stationaryNestedDepositTable hp) raw t :=
    (congrArg project viewEq).trans packedEq
  exact ⟨(congrArg Configuration.headA both).trans (rawPos t cap).1,
    (congrArg Configuration.headB both).trans (rawPos t cap).2⟩

end TwoTapes.Physical.Preparation
