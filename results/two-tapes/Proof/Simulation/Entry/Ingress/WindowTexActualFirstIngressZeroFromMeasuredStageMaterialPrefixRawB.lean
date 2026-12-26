module
public import WindowTexActualFirstIngressMountedBObsPrefixMaterial
public import WindowTexActualFirstDirectZeroPreparedMaterialPrefixBExterior
public import WindowTexActualFirstIngressZeroFromMeasuredStageMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual literal first local branch prefix, retaining original parent raw B beneath its temporary outer guide. The stage and exactly chosen physical branch use the real measured source, not an assumed future run. -/
theorem texActualFirstIngressZeroFromMeasuredStageMaterialPrefixRawB {p h b k r : Nat}
    (hp : 0<p) (h0 : 0<h) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r)
    (C : TexActualR6FirstDirectFixedBanksMaterial k (2*TexOriginalDirectDonorA p h)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (high : Fin (2*TexOriginalDirectDonorA p h) → Bool)
    (choice : C.choose=texActualFirstIngressChoiceTableMaterial high)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (slotLow : Fin (2*TexOriginalDirectDonorA p h) → Bool)
    (zeroTable : C.zero=texActualFirstDirectZeroThirteenBankMaterial hp hd hh hr hg guide slotLow)
    (c : Configuration (texActualR6FirstDirectStageModeCountMaterial k) (2*TexOriginalDirectDonorA p h)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (paid : Nat) (D Bc : Int)
    (earlier : ∀ t<paid,(run C.stage c t).state≠
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (hit : (run C.stage c paid).state=
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (chart : high ((run C.stage c paid).tapeA (run C.stage c paid).headA)=true)
    (atD : (run C.stage c paid).headB=D) (span : D≤Bc-1)
    (rightChart : ∀ z,D≤z → z≤Bc-1 →
      guide ((run C.stage c paid).tapeB z)=decide (z=Bc-1))
    (lowChart : ∀ i≤4,slotLow ((run C.stage c paid).tapeA
      ((run C.stage c paid).headA+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4,stationarySlotPayload (by decide : 0<2) ((run C.stage c paid).tapeA
      ((run C.stage c paid).headA+Int.ofNat i))=(if i=4 then (1 : Fin 2) else 0))
    (ownsA ownsB permitCode writeRecord writeHeader : Int → Prop)
    (stageVisits : ∀ t≤paid,ownsA (run C.stage c t).headA ∧ ownsB (run C.stage c t).headB)
    (aLease : ∀ i≤4,ownsA ((run C.stage c paid).headA+Int.ofNat i))
    (bLease : ∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (rightLease : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (code : permitCode (Bc-1)) (zeroGrant : writeHeader Bc)
    (stageRaw:∀ t≤paid,∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((run C.stage c t).tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) :
    let gr:=texEpochRecordGuidePos hg
    let _y:=run C.stage c paid
    let localPaid:=(((Bc-1)-D).toNat+1+1)+11+2
    let total:=paid+1+localPaid
    let full:=texActualR6FirstDirectFixedIngressTableMaterial C
    let R:=run full (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 c)))
    let out:=R total
    let _H:=texChildHeaderPackedWriter hd
    let _w:=unitRulerOld hr (stationarySlotOld gr (out.tapeB Bc))
    ∀ t≤total,∀ z,z<Bc-1 → stationarySlotOld gr ((R t).tapeB z)=stationarySlotOld gr (c.tapeB z) :=by
  intro gr y localPaid total full R out H w
  let start:=phaseSpliceView (0:Fin 2) y
  let seed:=phaseSpliceView (0:Fin 13) y
  have measured:=texActualFirstDirectZeroPreparedMaterialPrefixBExterior hp h0 hd hh hr hg guide start rfl
    D Bc atD span rightChart slotLow lowChart endChart ownsA ownsB permitCode writeRecord writeHeader aLease bLease rightLease code zeroGrant
  have branchHeld:∀ t≤localPaid,∀ z,z<Bc-1 → stationarySlotOld gr ((run C.zero seed t).tapeB z)=stationarySlotOld gr (y.tapeB z):=by
    intro t ht z hz
    rw [zeroTable]
    exact congrArg (stationarySlotOld gr) (measured t ht z hz)
  have zeroChart:∀ i<2^(0:Nat),high (y.tapeA (y.headA+Int.ofNat i))=decide (i+1=2^(0:Nat)):=by
    intro i cap
    have i0:i=0:=by omega
    subst i
    change high (y.tapeA (y.headA+0))=true
    rw [Int.add_zero]
    exact chart
  exact texActualFirstIngressMountedBObsPrefixMaterial C high choice c paid 0 localPaid earlier hit zeroChart ownsA ownsB stageVisits
    (stationarySlotOld gr) (Bc-1) (fun t ht z _=>stageRaw t ht z)
      (fun impossible=>False.elim ((Nat.lt_irrefl 0) impossible)) (fun _=>branchHeld)

end TwoTapes.Physical.Preparation
