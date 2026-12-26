module
public import WindowTexOriginalSharedNestedDepositMeasured
public import WindowTexOriginalDirectEndpointDepositRun

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Measured deposit on the fixed shared carrier from the actual A
source endpoint and the reached B record origin. No header or
return-plane write is granted by the record lease. -/
theorem texOriginalDirectEndpointDepositMeasured {p b h : Nat} (hp : 0<p)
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
    let project := fun x : Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b) =>
      packedBFieldProject hd (packedBFieldProject hh (packedBFieldProject hr x))
    let R := run (texOriginalDirectEndpointDepositTable (h:=h) hp hd hh hr) seed
    let n := 4*m+1
    (∀ t<n,(R t).state=0) ∧ (R n).state=1 ∧
    (R n).headA=S+Int.ofNat (4*m) ∧ (R n).headB=C+Int.ofNat (4*m) ∧
    (∀ t≤n,(R t).tapeA=seed.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ z, (project (R t)).tapeB z≠(project seed).tapeB z → writeRecords z)) ∧
    (∀ i≤4*m,stationaryTaggedSlotData hp ((project (R n)).tapeB (C+Int.ofNat i))=
      stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (seed.tapeA (S+Int.ofNat i))) ∧
      stationaryTaggedSlotLast ((project (R n)).tapeB (C+Int.ofNat i))=
        (if i=4*m then (1 : Fin 2) else 0)) ∧
    (∀ z,stationaryTaggedSlotOld hp ((project (R n)).tapeB z)=
      stationaryTaggedSlotOld hp ((project seed).tapeB z)) ∧
    (∀ z,(∀ i≤4*m,z≠C+Int.ofNat i) → (project (R n)).tapeB z=(project seed).tapeB z) := by
  intro project R n
  let c := texOriginalDirectDepositCfgView hp seed
  let orig := run (texOriginalSharedNestedDepositTable (h:=h) hp hd hh hr) c
  have atlas (i : Nat) (hi : i≤4*m) :
      stationaryTaggedSlotLast (c.tapeA (S+Int.ofNat i))=(if i=4*m then (1 : Fin 2) else 0) :=
    (texOriginalDirectDepositAViewFields hp (seed.tapeA (S+Int.ofNat i))).2.trans (chart i hi)
  obtain ⟨early,finish,headA,headB,held,fields,oldB,exterior⟩ :=
    texOriginalSharedNestedDepositMeasured hp hd hh hr c S C m entry atA atB atlas
      ownsA ownsB writeRecords grantA grantB
  have replay (i : Nat) : texOriginalDirectDepositCfgView hp (R i)=orig i :=
    (texOriginalDirectEndpointDepositRun hp hd hh hr seed i).1
  have state (i : Nat) : (R i).state=(orig i).state := congrArg Configuration.state (replay i)
  have atA' (i : Nat) : (R i).headA=(orig i).headA := congrArg Configuration.headA (replay i)
  have atB' (i : Nat) : (R i).headB=(orig i).headB := congrArg Configuration.headB (replay i)
  have sameB (i : Nat) : (R i).tapeB=(orig i).tapeB := congrArg Configuration.tapeB (replay i)
  let decode := fun w => unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))
  have words (i : Nat) (z : Int) : (project (R i)).tapeB z=decode ((orig i).tapeB z) := by
    change decode ((R i).tapeB z)=decode ((orig i).tapeB z)
    exact congrArg (fun tape : Int → Fin (TexOriginalSharedFrameB p b) => decode (tape z)) (sameB i)
  refine ⟨fun i hi=>(state i).trans (early i hi),(state n).trans finish,
    (atA' n).trans headA,(atB' n).trans headB,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨_,a,b,lease⟩ := held i hi
    refine ⟨(texOriginalDirectEndpointDepositRun hp hd hh hr seed i).2,
      (atA' i).symm ▸ a,(atB' i).symm ▸ b,?_⟩
    intro z diff
    exact lease z (fun no=>diff ((words i z).trans no))
  · intro i hi
    obtain ⟨data,edge⟩ := fields i hi
    rw [words]
    refine ⟨data.trans ?_,edge⟩
    exact (texOriginalDirectDepositAViewFields hp (seed.tapeA (S+Int.ofNat i))).1
  · intro z
    rw [words]
    exact oldB z
  · intro z no
    rw [words]
    exact exterior z no

end TwoTapes.Physical.Preparation
