module
public import WindowTexActualZeroSixNamedMeasuredMaterial
public import WindowTexActualZeroSixRawHeaderTokenMaterial
public import WindowTexOriginalFirstDirectActuallyEntersBc
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Raw token/first/last at the actual zero 4+6 midpoint, from the
actual Bc arrival and paid zero-six raw token theorem. -/
theorem texActualFirstDirectZeroMidRawTokenMaterial {p h b r : Nat}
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
    let gr:=texEpochRecordGuidePos hg
    let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
    let pTime:=((Bc-1)-D).toNat+1+1
    let R:=run T (phaseSpliceOldCfg 2 c)
    let _y:=R pTime
    let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let S:=phaseSpliceTable T prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
    let Q:=run S (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let midTime:=pTime+11
    let H:=texChildHeaderPackedWriter hd
    let w:=unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB Bc))
    H.token w=false ∧ H.first w=false ∧ H.last w=false := by
  intro gr T pTime R y prep S Q midTime H w
  have park : ownsA c.headA := by simpa using aLease 0 (by decide)
  have atBc : ownsB Bc := by simpa using (bLease 0 (by decide)).1
  have near:=texOriginalFirstDirectActuallyEntersBc guide c entry D Bc atD span rightChart ownsA ownsB park rightLease atBc
  let c0:=phaseSpliceView (0:Fin 2) y
  have a0 : c0.headA=c.headA := by
    change y.headA=c.headA
    exact congrArg Configuration.headA near.2.1
  have b0 : c0.headB=Bc := congrArg Configuration.headB near.2.1
  have A0 : c0.tapeA=c.tapeA := by
    change y.tapeA=c.tapeA
    exact congrArg Configuration.tapeA near.2.1
  have B0 : c0.tapeB=c.tapeB := by
    change y.tapeB=c.tapeB
    exact congrArg Configuration.tapeB near.2.1
  have low0 (i : Nat) (hi : i≤4) : slotLow (c0.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    rw [A0]; exact lowChart i hi
  have end0 (i : Nat) (hi : i≤4) : stationarySlotPayload (by decide : 0<2)
      (c0.tapeA (c.headA+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0) := by
    rw [A0]; exact endChart i hi
  have fields := texActualZeroSixRawHeaderTokenMaterial hp h0 hd hh hr hg c0 rfl c.headA Bc a0 b0
    slotLow low0 end0 ownsA ownsB writeRecord writeHeader aLease bLease zeroGrant
  have yState:y.state=3 := congrArg Configuration.state near.2.1
  obtain ⟨_,post⟩:=runPhaseSpliceAtFirst T prep (3:Fin 4)
    (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2))) (phaseSpliceOldCfg 2 c) pTime yState near.1
  let Z:=run prep (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0))
  have endQ : Q midTime=phaseSpliceNewCfg 4 (Z 11) := post 10
  change H.token (unitRulerOld hr (stationarySlotOld gr ((Z 11).tapeB Bc)))=false ∧
    H.first (unitRulerOld hr (stationarySlotOld gr ((Z 11).tapeB Bc)))=false ∧
    H.last (unitRulerOld hr (stationarySlotOld gr ((Z 11).tapeB Bc)))=false at fields
  change H.token (unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB Bc)))=false ∧
    H.first (unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB Bc)))=false ∧
    H.last (unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB Bc)))=false
  rw [endQ]
  exact fields

end TwoTapes.Physical.Preparation
