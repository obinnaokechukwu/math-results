module
public import WindowTexOriginalSharedNestedDepositRun

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Measured deposit on the fixed shared carrier from the actual A
source endpoint and the reached B record origin. No header or
return-plane write is granted by the record lease. -/
theorem texOriginalSharedNestedDepositMeasured {p b h : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (seed : Configuration 2 (2*(p*h)) (TexOriginalSharedFrameB p b))
    (S C : Int) (m : Nat) (entry : seed.state=0)
    (atA : seed.headA=S) (atB : seed.headB=C)
    (chart : ∀ i≤4*m,stationaryTaggedSlotLast (seed.tapeA (S+Int.ofNat i))=
       (if i=4*m then (1 : Fin 2) else 0))
    (ownsA ownsB writeRecords : Int → Prop)
    (grantA : ∀ i≤4*m,ownsA (S+Int.ofNat i))
    (grantB : ∀ i≤4*m,ownsB (C+Int.ofNat i) ∧ writeRecords (C+Int.ofNat i)) :
    let project := fun x : Configuration 2 (2*(p*h)) (TexOriginalSharedFrameB p b) =>
      packedBFieldProject hd (packedBFieldProject hh (packedBFieldProject hr x))
    let R := run (texOriginalSharedNestedDepositTable (h:=h) hp hd hh hr) seed
    let n := 4*m+1
    (∀ t<n,(R t).state=0) ∧ (R n).state=1 ∧
    (R n).headA=S+Int.ofNat (4*m) ∧ (R n).headB=C+Int.ofNat (4*m) ∧
    (∀ t≤n,(R t).tapeA=seed.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ z, (project (R t)).tapeB z≠(project seed).tapeB z → writeRecords z)) ∧
    (∀ i≤4*m,stationaryTaggedSlotData hp ((project (R n)).tapeB (C+Int.ofNat i))=
      stationaryTaggedSlotData hp (seed.tapeA (S+Int.ofNat i)) ∧
      stationaryTaggedSlotLast ((project (R n)).tapeB (C+Int.ofNat i))=
        (if i=4*m then (1 : Fin 2) else 0)) ∧
    (∀ z,stationaryTaggedSlotOld hp ((project (R n)).tapeB z)=
      stationaryTaggedSlotOld hp ((project seed).tapeB z)) ∧
    (∀ z,(∀ i≤4*m,z≠C+Int.ofNat i) → (project (R n)).tapeB z=(project seed).tapeB z) := by
  intro project R n
  have measured := stationaryNestedDepositRun hp (project seed) S C m entry atA atB chart
    ownsA ownsB writeRecords grantA grantB
  have replay (t : Nat) : project (R t)=run (stationaryNestedDepositTable hp) (project seed) t :=
    (texOriginalSharedNestedDepositRun hp hd hh hr seed t).1
  obtain ⟨early,done,poseA,poseB,visits,words,raw,exterior⟩ := measured
  have terminal := replay n
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t cap
    have h := replay t
    exact (congrArg Configuration.state h).trans (early t cap)
  · exact (congrArg Configuration.state terminal).trans done
  · exact (congrArg Configuration.headA terminal).trans poseA
  · exact (congrArg Configuration.headB terminal).trans poseB
  · intro t cap
    have h := replay t
    have held := visits t cap
    have a : (R t).tapeA=seed.tapeA := (congrArg Configuration.tapeA h).trans held.1
    have ha : (R t).headA=(run (stationaryNestedDepositTable hp) (project seed) t).headA :=
      congrArg Configuration.headA h
    have hb : (R t).headB=(run (stationaryNestedDepositTable hp) (project seed) t).headB :=
      congrArg Configuration.headB h
    refine ⟨a,?_,?_,?_⟩
    · rw [ha]
      exact held.2.1
    · rw [hb]
      exact held.2.2.1
    · intro z diff
      rw [h] at diff
      exact held.2.2.2 z diff
  · rw [terminal]
    exact words
  · rw [terminal]
    exact raw
  · rw [terminal]
    exact exterior

end TwoTapes.Physical.Preparation
