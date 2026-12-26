module
public import WindowTexActualFirstDirectZeroThirteenNamedMeasuredMaterial
public import WindowTexActualFirstDirectZeroThirteenBankNamedSixMaterial
public import WindowTexActualFirstIngressZeroMeasuredMountMaterial
public import WindowTexActualFirstIngressOtherTerminalExcludedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real zero-child ingress from the actual paid staging boundary.
The selected branch is the literal zero13 table. Its actual producing
seek, five-column deposit, coupled rewind, raw zero header clear and
return code are all supplied by its measured theorem; no local
branch trace or future stop is a premise. -/
theorem texActualFirstIngressZeroFromMeasuredStageMaterial {p h b k r : Nat}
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
    (code : permitCode (Bc-1)) (zeroGrant : writeHeader Bc) :
    let gr:=texEpochRecordGuidePos hg
    let y:=run C.stage c paid
    let localPaid:=(((Bc-1)-D).toNat+1+1)+11+2
    let total:=paid+1+localPaid
    let full:=texActualR6FirstDirectFixedIngressTableMaterial C
    let R:=run full (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 c)))
    let out:=R total
    let H:=texChildHeaderPackedWriter hd
    let w:=unitRulerOld hr (stationarySlotOld gr (out.tapeB Bc))
    (∀ t<total,(R t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
      (R t).state≠texActualR6FirstDirectZeroTerminalMaterial k) ∧
    out.state=texActualR6FirstDirectZeroTerminalMaterial k ∧
    out.headA=y.headA ∧ out.headB=Bc ∧ out.tapeA=y.tapeA ∧
    (H.token w=false ∧ H.first w=false ∧ H.last w=false) ∧
    unitRulerBits (stationarySlotOld gr (out.tapeB (Bc-1)))=texFirstDirectReturnCode ∧
    (∀ i≤4,stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (out.tapeB (Bc+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (y.tapeA (y.headA+Int.ofNat i))) ∧
    (∀ z,z<Bc-1 → out.tapeB z=y.tapeB z) ∧
    ∀ t≤total,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro gr y localPaid total full R out H w
  let start:=phaseSpliceView (0:Fin 2) y
  let seed:=phaseSpliceView (0:Fin 13) y
  have measured:=texActualFirstDirectZeroThirteenNamedMeasuredMaterial hp h0 hd hh hr hg guide start rfl
    D Bc atD span rightChart slotLow lowChart endChart ownsA ownsB permitCode writeRecord writeHeader
    aLease bLease rightLease code zeroGrant
  have raw:=texActualFirstDirectZeroThirteenNamedRawTokenAllVisitsMaterial hp h0 hd hh hr hg guide start rfl
    D Bc atD span rightChart slotLow lowChart endChart ownsA ownsB permitCode writeRecord writeHeader
    aLease bLease rightLease code zeroGrant
  let firstBank:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
  let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
  let S:=phaseSpliceTable firstBank prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
  let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
  let op:=texOriginalFixedGuidePlaneOldTable gr (texParentFirstDirectAuthor (a:=2*TexOriginalDirectDonorA p h) hr)
  let V:=phaseSpliceTable S op midStop (0:Fin 3)
  let localSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 start))
  let W:=run V localSeed
  have seedEq : seed=localSeed := rfl
  have aliasEq : texActualFirstDirectZeroThirteenBankNamedSixMaterial (h:=h) hp hd hh hr hg guide slotLow=V := rfl
  have sameTable : C.zero=V := zeroTable.trans
    ((texActualFirstDirectZeroThirteenBankNamedSixEqMaterial (h:=h) hp hd hh hr hg guide slotLow).trans aliasEq)
  have same (i : Nat) : run C.zero seed i=W i := by rw [seedEq,sameTable]
  have localFirst : ∀ t<localPaid,(run C.zero seed t).state≠phaseSpliceNewMode 10 (2:Fin 3) := by
    intro t cap
    rw [same]
    exact measured.1 t cap
  have localDone : (run C.zero seed localPaid).state=phaseSpliceNewMode 10 (2:Fin 3) := by
    rw [same]
    exact measured.2.1
  have localVisits : ∀ t≤localPaid,ownsA (run C.zero seed t).headA ∧ ownsB (run C.zero seed t).headB := by
    intro t cap
    rw [same]
    exact raw.2.1 t cap
  have zeroChart : ∀ i<2^(0:Nat),high (y.tapeA (y.headA+Int.ofNat i))=decide (i+1=2^(0:Nat)) := by
    intro i cap
    have i0 : i=0 := by omega
    subst i
    change high (y.tapeA (y.headA+0))=true
    rw [Int.add_zero]
    exact chart
  have localPos : 0<localPaid := by dsimp [localPaid]; omega
  obtain ⟨first,done,final,visits⟩:=texActualFirstIngressZeroMeasuredMountMaterial C high choice c paid 0 localPaid
    rfl localPos earlier hit zeroChart ownsA ownsB stageVisits localFirst localDone localVisits
  have other:=texActualFirstIngressZeroOtherTerminalExcludedMaterial C high choice c paid 0 rfl
    earlier hit zeroChart ownsA ownsB stageVisits
  have final' : out=phaseSpliceNewCfg ((texActualR6FirstDirectStageModeCountMaterial k+3)+35)
      (W localPaid) := by
    exact final.trans (congrArg (phaseSpliceNewCfg ((texActualR6FirstDirectStageModeCountMaterial k+3)+35)) (same localPaid))
  refine ⟨fun t cap=>⟨other t,first t cap⟩,done,?_,?_,?_,?_,?_,?_,?_,visits⟩
  · rw [final']; exact measured.2.2.1
  · rw [final']; exact measured.2.2.2.1
  · rw [final']; exact measured.2.2.2.2.1
  · have hh' : w=unitRulerOld hr (stationarySlotOld gr ((W localPaid).tapeB Bc)) := by
      dsimp [w]
      rw [final']
      rfl
    rw [hh']
    exact raw.1
  · rw [final']; exact measured.2.2.2.2.2.2.1
  · intro i cap
    rw [final']; exact measured.2.2.2.2.2.2.2.1 i cap
  · intro z cap
    rw [final']; exact raw.2.2 z cap

end TwoTapes.Physical.Preparation
