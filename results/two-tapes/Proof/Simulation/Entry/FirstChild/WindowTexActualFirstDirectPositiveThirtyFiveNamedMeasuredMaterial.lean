module
public import WindowTexActualFirstDirectPositiveThirtyFiveBankMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The literal selected positive bank is the exact physically
measured original parent donor, Bc arm, header and deposit-return
table. This restates the actual measured theorem on the named
fixed bank, not on a new or supplied trace. -/
theorem texActualFirstDirectPositiveThirtyFiveNamedMeasuredMaterial {p h b r : Nat}
    (hp : 0<p) (hh : 0<h) (hb : 0<(2*(p*(UnitRulerB b)))) (hm : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hbHeader : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (home live low high originalLast guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Bp Bc : Int) (s e : Nat) (sPos : 0<s) (pos : 0<e)
    (atD : c.headB=Bp+Int.ofNat s) (span : c.headB≤Bc-1)
    (homeChart : ∀ z,Bp≤z → z≤c.headB → home (c.tapeB z)=decide (z=Bp))
    (corrected : ∀ i<e,let w := c.tapeB (Bp+Int.ofNat i)
      live w=true ∧ low w=decide (i=0) ∧ high w=decide (i+1=e))
    (header : ∀ i<s,originalLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (rightChart : ∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB grantA permitCode grantChild : Int → Prop) (park : ownsA c.headA)
    (leaseA : ∀ i<e,ownsA (c.headA+Int.ofNat i) ∧ grantA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<e,ownsB (Bp+Int.ofNat i))
    (corridor : ∀ z,Bp≤z → z≤c.headB → ownsB z)
    (headerLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (rightLease : ∀ z,c.headB≤z → z≤Bc-1 → ownsB z)
    (code : permitCode (Bc-1))
    (childRead : ∀ i≤e,ownsB (Bc+Int.ofNat i))
    (childWrite : ∀ i<e,grantChild (Bc+Int.ofNat i))
    (m : Nat) (eScale : e=texShortExponent s) (mScale : m=2^e)
    (lowDecode : (Fin 2 × Fin 2 × Fin 2 × Fin p × Fin h) → Bool)
    (slotLow : ∀ i≤4*m,lowDecode (texActualDonorProtectedMaterial hp hh (c.tapeA (c.headA+Int.ofNat i)))=
      decide (i=0))
    (endChart : ∀ i≤4*m,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4*m then (1 : Fin 2) else 0))
    (writeRecord : Int → Prop)
    (recordA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i))
    (recordB : ∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i) ∧ writeRecord ((Bc+Int.ofNat e)+Int.ofNat i))
    (backLease : ∀ i≤e,ownsB ((Bc+Int.ofNat e)-Int.ofNat i)) :
    let hr := texEpochRecordGuidePos hg
    let finalTable := texActualFirstDirectPositiveThirtyFiveBankMaterial hp hh hb hm hbHeader hg
      home live low high originalLast guide lowDecode
    let origin := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c)
    let pTime := (s+1)+(e+(e+e))+s
    let aTime := ((Bc-1)-c.headB).toNat+1+1
    let paid := pTime+aTime+(e+(e+e)+2+e)
    let V := run finalTable (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 11 (phaseSpliceOldCfg 4 origin)))
    let n := 4*m+1
    let tail := n+(n+n+(e+e))
    let stop := paid+tail
    let atPrepared := phaseSpliceNewMode 25 (phaseSpliceNewMode 2 (7 : Fin 8))
    let z := V stop
    (∀ t<stop,(V t).state≠atPrepared) ∧ z.state=atPrepared ∧
    z.headA=c.headA ∧ z.headB=Bc ∧
    texPositiveChildStartInReservedB hb hbHeader (stationarySlotOld hr (z.tapeB Bc))=true ∧
    unitRulerBits (stationarySlotOld hr (z.tapeB (Bc-1)))=texFirstDirectReturnCode ∧
    (∀ i<e,let w := unitRulerOld hbHeader (stationarySlotOld hr (z.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hb).token w=true ∧
      (texChildHeaderPackedWriter hb).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hb).last w=decide (i+1=e)) ∧
    (∀ i≤4*m,
      stationaryTaggedSlotData hp (unitRulerOld hb (unitRulerOld hm (unitRulerOld hbHeader
        (stationarySlotOld hr (z.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))=
      (texActualDonorProtectedMaterial hp hh (c.tapeA (c.headA+Int.ofNat i))).2.2.2.1) ∧
    (∀ w,w<Bc-1→
      stationarySlotPayload hr (z.tapeB w)=stationarySlotPayload hr (c.tapeB w) ∧
      texHeaderBody hb (unitRulerOld hbHeader (stationarySlotOld hr (z.tapeB w)))=
        texHeaderBody hb (unitRulerOld hbHeader (stationarySlotOld hr (c.tapeB w)))) ∧
    (∀ w,texActualDonorProtectedMaterial hp hh (z.tapeA w)=
      texActualDonorProtectedMaterial hp hh (c.tapeA w)) ∧ e<s ∧ m=2^e ∧
    (∀ t≤stop,ownsA (V t).headA ∧ ownsB (V t).headB) ∧
    (∀ w,w<Bc-1→unitRulerOld hbHeader (stationarySlotOld hr (z.tapeB w))=unitRulerOld hbHeader (stationarySlotOld hr (c.tapeB w)) ∧
      unitRulerBits (stationarySlotOld hr (z.tapeB w))=unitRulerBits (stationarySlotOld hr (c.tapeB w))) ∧
    (∀ w,w<Bc-1→z.tapeB w=c.tapeB w) := by
  intro hr finalTable origin pTime aTime paid V n tail stop atPrepared z
  exact texActualFirstDirectPositivePreparedThirtyFiveMaterial hp hh hb hm hbHeader hg home live low high originalLast guide
    c entry Bp Bc s e sPos pos atD span homeChart corrected header rightChart
    ownsA ownsB grantA permitCode grantChild park leaseA leaseB corridor headerLease rightLease
    code childRead childWrite m eScale mScale lowDecode slotLow endChart writeRecord recordA recordB backLease

end TwoTapes.Physical.Preparation
