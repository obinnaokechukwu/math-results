module
public import WindowTexActualFirstIngressPositiveFromMeasuredStageMaterial
public import WindowTexActualFirstIngressPositiveRecordEndFromMeasuredStageMaterial
public import WindowTexActualFirstIngressZeroFromMeasuredStageMaterial
public import WindowTexActualFirstIngressZeroRecordEndFromMeasuredStageMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact measured common physical outcome of the two original
first-direct local branches, on the literal same fixed C table and
one literal stage seed. The record-end field is the actual raw tagged
bit, not the logical mark. This is a proposition, not a certificate
or an assumed execution. -/
def TexActualFirstIngressMeasuredOutcomeMaterial {p h b k r : Nat}
    (hp : 0<p) (h0 : 0<h) (hd : 0<2*(p*(UnitRulerB b)))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (C : TexActualR6FirstDirectFixedBanksMaterial k (2*TexOriginalDirectDonorA p h)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (seed : Configuration (texActualR6FirstDirectStageModeCountMaterial k)
      (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (stagePaid localPaid e m : Nat) (Bc : Int) (ownsA ownsB : Int→Prop) : Prop :=
  let gr:=texEpochRecordGuidePos hg
  let y:=run C.stage seed stagePaid
  let total:=stagePaid+1+localPaid
  let R:=run (texActualR6FirstDirectFixedIngressTableMaterial C)
    (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 seed)))
  let out:=R total
  let H:=texChildHeaderPackedWriter hd
  (∀ t<total,(R t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
    (R t).state≠texActualR6FirstDirectZeroTerminalMaterial k) ∧
  out.state=(if e=0 then texActualR6FirstDirectZeroTerminalMaterial k else texActualR6FirstDirectPositiveTerminalMaterial k) ∧
  out.headA=y.headA ∧ out.headB=Bc ∧
  (if e=0 then
    let w:=unitRulerOld hr (stationarySlotOld gr (out.tapeB Bc))
    H.token w=false ∧ H.first w=false ∧ H.last w=false
  else ∀ i<e,let w:=unitRulerOld hr (stationarySlotOld gr (out.tapeB (Bc+Int.ofNat i)))
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
  unitRulerBits (stationarySlotOld gr (out.tapeB (Bc-1)))=texFirstDirectReturnCode ∧
  (∀ i≤4*m,stationaryTaggedSlotData hp (texHeaderBody hd
    (unitRulerOld hr (stationarySlotOld gr (out.tapeB ((Bc+Int.ofNat e)+Int.ofNat i)))))=
    texActualGuidedDepositDataMaterial hp (y.tapeA (y.headA+Int.ofNat i))) ∧
  (∀ i≤4*m,stationaryTaggedSlotLast (texHeaderBody hd
    (unitRulerOld hr (stationarySlotOld gr (out.tapeB ((Bc+Int.ofNat e)+Int.ofNat i)))))=
    (if i=4*m then (1:Fin 2) else 0)) ∧
  (∀ z,texActualDonorProtectedMaterial hp h0 (out.tapeA z)=texActualDonorProtectedMaterial hp h0 (y.tapeA z)) ∧
  (∀ z,z<Bc-1 → out.tapeB z=y.tapeB z) ∧
  ∀ t≤total,ownsA (R t).headA ∧ ownsB (R t).headB

end TwoTapes.Physical.Preparation
