module
public import WindowTexActualZeroAfterBcInputsMaterial
public import WindowTexActualFirstDirectZeroMidRunMaterial
public import WindowTexActualZeroSixNamedRecordEndMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual four-plus-six midpoint mode, exact configuration image and
visits. Both measured subbank runs are genuine native source owners. -/
theorem texActualFirstDirectZeroMidRecordEndMaterial {p h b r : Nat}
    (hp : 0<p) (h0 : 0<h) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (D Bc : Int) (atD : c.headB=D) (span : D≤Bc-1)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (slotLow : Fin (2*TexOriginalDirectDonorA p h) → Bool)
    (lowChart : ∀ i≤4,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4 then (1:Fin 2) else 0))
    (ownsA ownsB writeRecord writeHeader : Int → Prop)
    (aLease : ∀ i≤4,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (rightLease : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (zeroGrant : writeHeader Bc) :
    let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
    let pTime:=((Bc-1)-D).toNat+1+1
    let R:=run T (phaseSpliceOldCfg 2 c)
    let y:=R pTime
    let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let S:=phaseSpliceTable T prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
    let Q:=run S (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let midTime:=pTime+11
    let _midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
    let c0:=phaseSpliceView (0:Fin 2) y
    let _Z0:=run prep (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0))
    let gr:=texEpochRecordGuidePos hg
    ∀ i≤4,stationaryTaggedSlotLast (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB (Bc+Int.ofNat i)))))=
        (if i=4 then (1:Fin 2) else 0) := by
  intro T pTime R y prep S Q midTime midStop c0 Z0 gr
  have park : ownsA c.headA := by simpa using aLease 0 (by decide)
  have atBc : ownsB Bc := by simpa using (bLease 0 (by decide)).1
  have near:=texOriginalFirstDirectActuallyEntersBc guide c entry D Bc atD span rightChart ownsA ownsB park rightLease atBc
  have a0 : c0.headA=c.headA := by
    change y.headA=c.headA
    exact congrArg Configuration.headA near.2.1
  have b0 : c0.headB=Bc := congrArg Configuration.headB near.2.1
  have A0 : c0.tapeA=c.tapeA := by
    change y.tapeA=c.tapeA
    exact congrArg Configuration.tapeA near.2.1
  have low0 (i : Nat) (hi : i≤4) : slotLow (c0.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    rw [A0]; exact lowChart i hi
  have end0 (i : Nat) (hi : i≤4) : stationarySlotPayload (by decide : 0<2)
      (c0.tapeA (c.headA+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0) := by
    rw [A0]; exact endChart i hi
  obtain ⟨_,_,final,_⟩ := texActualFirstDirectZeroMidRunMaterial hp h0 hd hh hr hg
    guide c entry D Bc atD span rightChart slotLow lowChart endChart
    ownsA ownsB writeRecord writeHeader aLease bLease rightLease zeroGrant
  have recordEnd := texActualZeroSixNamedRecordEndMaterial hp h0 hd hh hr hg c0 rfl c.headA Bc a0 b0
    slotLow low0 end0 ownsA ownsB writeRecord writeHeader aLease bLease zeroGrant
  have final' : Q midTime=phaseSpliceNewCfg 4 (Z0 11) := final
  intro i cap
  rw [final']
  exact recordEnd i cap

end TwoTapes.Physical.Preparation
