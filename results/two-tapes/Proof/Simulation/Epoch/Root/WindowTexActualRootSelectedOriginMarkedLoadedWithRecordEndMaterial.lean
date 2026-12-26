module
public import WindowTexActualRootSelectedOriginMarkedPositiveLoadMaterial
public import WindowTexActualEpochRootLoadedRecordEndSpliceMaterial
public import WindowTexActualRootRecordEndReadbackMaterial
public import WindowTexActualRootUnaryHeaderDigitsReadbackMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual root loader followed by the actual independent
RecordEnd author on its own attained right endpoint. The
same physical run returns B to D0 and has the genuine
inclusive record end chart. A stays at the final loaded
track's right point; the separate root home still follows. -/
theorem texActualRootSelectedOriginMarkedLoadedWithRecordEndMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (N : Nat) (positive : 0<N) (entry : c.state=0) (origin : c.headA=0)
    (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (minCenter : ∀ j,-Int.ofNat (N-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (N-1))
    (physical : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j=(symbol j z,decide (z=center j)))
    (chart : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let U:=texActualRootSelectedOriginMarkedFreshPrefixTableMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EG D
    let low:=fun w=>rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
    let high:=fun w=>rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
    let lanes:=(List.finRange k).filter (fun j=>decide (j≠last))
    let banks:=texActualRootSelectedLaneNonfinalBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG D E low high
    let F:=texActualRootLaneFoldBankMaterial banks lanes
    let V:=texActualRootSelectedLaneFinalBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG D E low high last
    let L:=phaseSpliceTable F.table V F.stop 0
    let launch:=phaseSpliceOldMode 11 (texActualRootLaneFoldLaunchMaterial banks lanes)
    let Old:=phaseSpliceTable U L 91 launch
    let c0:=phaseSpliceOldCfg 38 (phaseSpliceOldCfg 40 (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 2 c)))
    let oldSeed:=phaseSpliceOldCfg (F.count+11) c0
    let gate:=phaseSpliceNewMode 92 (phaseSpliceNewMode F.count (10:Fin 11))
    let Author:=texActualEpochRootRecordEndReverseTableMaterial
      (a:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) hp hd hh hr hg
    let T:=phaseSpliceTable Old Author gate 0
    let seed:=phaseSpliceOldCfg 3 oldSeed
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    ∃ loadPaid,loadPaid≤43*N+5+(k*(20*N+4)+(16*N+3)) ∧
      let paid:=loadPaid+(4*N+1)
      TexEpochMeasuredBankCut T seed paid (phaseSpliceNewMode (92+(F.count+11)) (2:Fin 3)) ownsA ownsB ∧
      paid≤43*N+5+(k*(20*N+4)+(16*N+3))+5*N ∧
      let reached:=run Old oldSeed loadPaid
      let out:=run T seed paid
      reached.headB=c.headB+Int.ofNat (4*N) ∧
      out.headA=center last+2*Int.ofNat N ∧ out.headB=c.headB ∧
      (∀ z,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z)=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z) j=decide (z=center j-2*Int.ofNat N)) ∧
      (∀ z,texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg (out.tapeB z)=
        texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg (reached.tapeB z)) ∧
      (∀ i≤4*N,let z:=c.headB+Int.ofNat i;
        (∀ j,read (out.tapeB z) j=(symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
        texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
        (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (out.tapeB z) j=false) ∧
        texActualEpochRootRecordEndReadMaterial hd hh hr hg (out.tapeB z)=(if i=4*N then (1:Fin 2) else 0)) ∧
      (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (out.tapeB (c.headB+Int.ofNat i));
        rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
        stationarySlotPayload (by decide : 0<2) (out.tapeA z)=(if z=0 then (1:Fin 2) else 0)) ∧
      (∀ z,texActualRootUnaryHeaderDigitsMaterial hd hr hg (out.tapeB z)=texActualRootUnaryHeaderDigitsMaterial hd hr hg (c.tapeB z)) :=by
  intro U low high lanes banks F V L launch Old c0 oldSeed gate Author T seed gr read
  obtain ⟨loadPaid,loadBound,oldCut,atA,atB,permHeld,guideHeld,rawHeld,columns,master,originChart⟩:=
    texActualRootSelectedOriginMarkedPositiveLoadMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last c N positive entry origin
      center symbol minCenter maxCenter physical chart ownsA ownsB writesA writesB grantA grantB
  let reached:=run Old oldSeed loadPaid
  have right : reached.headB=c.headB+Int.ofNat (4*N):=atB
  have leftGuide (i : Nat) (hi : i≤4*N) : texEpochRecordLeftRead hg (reached.tapeB (c.headB+Int.ofNat i))=decide (i=0):=(columns i hi).2.1
  obtain ⟨authorBound,cut,_,headA,headB,aHeld,held,endChart,_,_⟩:=
    texActualEpochRootLoadedRecordEndSpliceMaterial hp hd hh hr hg Old oldSeed loadPaid gate c.headB N positive ownsA ownsB writesB oldCut
      right leftGuide grantB
  let paid:=loadPaid+(4*N+1)
  let out:=run T seed paid
  have aSame : out.tapeA=reached.tapeA:=aHeld
  have bSame (z : Int) : texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg (out.tapeB z)=
      texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg (reached.tapeB z):=(held z).1
  refine ⟨loadPaid,loadBound,cut,Nat.add_le_add loadBound authorBound,right,headA.trans atA,headB,?_,?_,bSame,?_,?_,?_,?_⟩
  · intro z
    change texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z)=_
    rw [aSame]
    exact permHeld z
  · intro z lo hi j
    change texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z) j=_
    rw [aSame]
    exact guideHeld z lo hi j
  · intro i hi
    let z:=c.headB+Int.ofNat i
    have cell:=texActualRootRecordEndKeepsLaneGuideMaterial hp hd hh hr hg D E (out.tapeB z) (reached.tapeB z) (bSame z)
    have f:=columns i hi
    refine ⟨fun j=>(congrFun cell.1 j).trans (f.1 j),(held z).2.trans f.2.1,
      fun j=>(congrFun cell.2 j).trans (f.2.2 j),endChart i hi⟩
  · intro i hi
    let z:=c.headB+Int.ofNat i
    have cell:=texActualRootRecordEndKeepsMasterMaterial h0 hc hb hp hB hd hh hr hg (out.tapeB z) (reached.tapeB z) (bSame z)
    exact ⟨(congrArg (fun w=>rulerLowBit (unitRulerBits w)) cell).trans (master i hi).1,
      (congrArg (fun w=>rulerHighBit (unitRulerBits w)) cell).trans (master i hi).2⟩

  · intro z lo hi
    change stationarySlotPayload (by decide : 0<2) (out.tapeA z)=_
    rw [aSame]
    exact originChart z lo hi

  · intro z
    exact (texActualRootUnaryHeaderDigitsOfEndHeldMaterial hp hd hh hr hg (out.tapeB z) (reached.tapeB z) (bSame z)).trans
      (texActualRootUnaryHeaderDigitsOfReadbackMaterial hp hd hh hr hg (reached.tapeB z) (c.tapeB z) (rawHeld z))

end TwoTapes.Physical.Preparation
