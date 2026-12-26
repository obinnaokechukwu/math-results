module
public import WindowTexActualFirstIngressMeasuredOutcomeMaterial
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
theorem texActualFirstIngressZeroMeasuredOutcomeMaterial {p h b k r : Nat}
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
    let localPaid:=(((Bc-1)-D).toNat+1+1)+11+2
    TexActualFirstIngressMeasuredOutcomeMaterial hp h0 hd hr hg C c paid localPaid 0 1 Bc ownsA ownsB := by
  intro localPaid
  obtain ⟨early,done,atA,atB,tapeA,headerOut,opcode,dataOut,exterior,visits⟩ :=
    texActualFirstIngressZeroFromMeasuredStageMaterial hp h0 hd hh hr hg C high choice guide slotLow zeroTable
      c paid D Bc earlier hit chart atD span rightChart lowChart endChart ownsA ownsB permitCode writeRecord writeHeader
      stageVisits aLease bLease rightLease code zeroGrant
  have recordEnd := texActualFirstIngressZeroRecordEndFromMeasuredStageMaterial hp h0 hd hh hr hg C high choice guide slotLow zeroTable
      c paid D Bc earlier hit chart atD span rightChart lowChart endChart ownsA ownsB permitCode writeRecord writeHeader
      stageVisits aLease bLease rightLease code zeroGrant
  unfold TexActualFirstIngressMeasuredOutcomeMaterial
  dsimp only
  refine ⟨early,?_,atA,atB,?_,opcode,?_,?_,?_,exterior,visits⟩
  · rw [ite_eq_left (rfl : (0:Nat)=0)]
    exact done
  · rw [ite_eq_left (rfl : (0:Nat)=0)]
    exact headerOut
  · intro i hi
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using dataOut i hi
  · intro i hi
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using recordEnd i hi
  · intro z
    exact congrArg (fun tape=>texActualDonorProtectedMaterial hp h0 (tape z)) tapeA

end TwoTapes.Physical.Preparation
