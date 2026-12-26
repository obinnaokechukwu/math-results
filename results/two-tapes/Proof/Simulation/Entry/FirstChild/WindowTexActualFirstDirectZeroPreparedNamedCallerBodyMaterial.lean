module
public import WindowTexActualFirstDirectZeroPreparedFromMidTupleMaterial
public import WindowTexActualZeroCallerBodyAfterMeasuredCodeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual measured zero13 first direct branch preserves the caller's raw header body at Bc−1. Its genuine midpoint has full byte custody there, and the two actual code rows retain the inner carrier. -/
theorem texActualFirstDirectZeroPreparedNamedCallerBodyMaterial {p h b r : Nat}
    (hp : 0<p) (h0 : 0<h) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (D Bc : Int) (atD : c.headB=D) (span : D≤Bc-1)
    (rightChart : ∀ z,D≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1))
    (slotLow : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (lowChart : ∀ i≤4,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4 then (1:Fin 2) else 0))
    (ownsA ownsB permitCode writeRecord writeHeader : Int→Prop)
    (aLease : ∀ i≤4,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (rightLease : ∀ z,D≤z→z≤Bc-1→ ownsB z)
    (code : permitCode (Bc-1)) (zeroGrant : writeHeader Bc) :
    let gr:=texEpochRecordGuidePos hg
    let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
    let pTime:=((Bc-1)-D).toNat+1+1
    let R:=run T (phaseSpliceOldCfg 2 c)
    let _y:=R pTime
    let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let S:=phaseSpliceTable T prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
    let _Q:=run S (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let midTime:=pTime+11
    let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
    let op:=texOriginalFixedGuidePlaneOldTable gr (texParentFirstDirectAuthor (a:=2*TexOriginalDirectDonorA p h) hr)
    let V:=phaseSpliceTable S op midStop (0:Fin 3)
    let W:=run V (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c)))
    let paid:=midTime+2
    let _done:=phaseSpliceNewMode 10 (2:Fin 3)
    let z:=W paid
    texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (z.tapeB (Bc-1))))=
      texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc-1)))) := by
  let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
  let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
  let S:=phaseSpliceTable T prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
  let midTime:=((Bc-1)-D).toNat+1+1+11
  have park : ownsA c.headA := by simpa using aLease 0 (by decide)
  have atBc : ownsB Bc := by simpa using (bLease 0 (by decide)).1
  have mid:=texActualFirstDirectZeroMidMaterial hp h0 hd hh hr hg guide c entry D Bc atD span rightChart
    slotLow lowChart endChart ownsA ownsB writeRecord writeHeader aLease bLease rightLease zeroGrant
  have off : ∀ i≤4,Bc-1≠Bc+Int.ofNat i :=by
    intro i _
    change Bc-1≠Bc+(i:Int)
    omega
  exact texActualZeroCallerBodyAfterMeasuredCodeMaterial hd hr hg S (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    midTime c.headA Bc ownsA ownsB permitCode park atBc (rightLease (Bc-1) span le_rfl) code
    (c.tapeB (Bc-1)) ⟨mid.1,mid.2.1,mid.2.2.1,mid.2.2.2.1⟩
    (congrArg (fun w=>unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)) (mid.2.2.2.2.2.2.2.1 _ off))

end TwoTapes.Physical.Preparation
