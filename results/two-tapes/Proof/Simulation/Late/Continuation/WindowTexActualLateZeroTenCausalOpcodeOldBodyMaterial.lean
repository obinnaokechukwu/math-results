module
public import WindowTexActualLateZeroTenCausalSeamMaterial
public import WindowTexActualLateDirectChildAuthorPrefixBExteriorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualLateZeroTenCausalOpcodeOldBodyMaterial {p h b r : Nat}
    (hp : 0<p) (h0 : 0<h) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (D Bc : Int) (atD : c.headB=D) (span : D≤Bc-1)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (slotLow : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (lowChart : ∀ i≤4,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4 then (1:Fin 2) else 0))
    (ownsA ownsB permitCode writeRecord writeHeader : Int→Prop)
    (aLease : ∀ i≤4,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (rightLease : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (code : permitCode (Bc-1)) (zeroGrant : writeHeader Bc) :
    let gr := texEpochRecordGuidePos hg
    let seek := texOriginalRetainedSeekParentRight guide
    let advance := texOriginalLateDirectIngressAuthor hr gr
    let T := phaseSpliceTable seek advance (1:Fin 2) (0:Fin 2)
    let edge := phaseSpliceNewMode 2 (1:Fin 2)
    let pTime := ((Bc-1)-D).toNat+1+1
    let R := run T (phaseSpliceOldCfg 2 c)
    let _y := R pTime
    let prep := texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let launch : Fin 6 := phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2))
    let S := phaseSpliceTable T prep edge launch
    let Q := run S (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let paid := pTime+11
    let stop : Fin 6 := phaseSpliceNewMode 4 (1:Fin 2)
    let _done := phaseSpliceNewMode 4 stop
    let z := Q paid
    unitRulerOld hr (stationarySlotOld gr (z.tapeB (Bc-1)))=
      unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc-1))) := by
  intro gr seek advance T edge pTime R y prep launch S Q paid stop done z
  obtain ⟨_,_,_,seam⟩:=texActualLateZeroTenCausalSeamMaterial hp h0 hd hh hr hg guide c entry D Bc atD span
    rightChart slotLow lowChart endChart ownsA ownsB permitCode writeRecord writeHeader aLease bLease rightLease code zeroGrant
  let c0:=phaseSpliceView (0:Fin 2) y
  let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0)
  let tail:=run prep seed 11
  obtain ⟨c0A,c0B,c0TapeA,c0TapeB,_,localEnd⟩:=seam
  have low0 (i:Nat)(hi:i≤4):slotLow (c0.tapeA (c.headA+Int.ofNat i))=decide (i=0):=by
    rw [c0TapeA]
    exact lowChart i hi
  have end0 (i:Nat)(hi:i≤4):stationarySlotPayload (by decide:0<2) (c0.tapeA (c.headA+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0):=by
    rw [c0TapeA]
    exact endChart i hi
  have held:=texActualLateZeroSixPrefixBExteriorMaterial hp h0 hd hh hr hg c0 rfl c.headA Bc c0A c0B slotLow low0 end0
  have tailWord:tail.tapeB (Bc-1)=c0.tapeB (Bc-1):=held 11 le_rfl (Bc-1) (by omega)
  have writeWord:z.tapeB (Bc-1)=texLaneGuidePackedLateDirectCode hr gr (c.tapeB (Bc-1)):=by
    have endEq:z=phaseSpliceNewCfg 4 tail:=localEnd
    have c0Eq:c0.tapeB=overwrite c.tapeB (Bc-1) (texLaneGuidePackedLateDirectCode hr gr (c.tapeB (Bc-1))):=c0TapeB
    rw [endEq]
    change tail.tapeB (Bc-1)=_
    rw [tailWord,c0Eq]
    simp [overwrite]
  rw [writeWord]
  exact (texLaneGuidePackedLateDirectCodeFields hr gr (c.tapeB (Bc-1))).2.2

end TwoTapes.Physical.Preparation
