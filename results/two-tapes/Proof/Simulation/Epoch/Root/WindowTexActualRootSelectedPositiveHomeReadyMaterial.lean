module
public import WindowTexActualRootSelectedOriginMarkedLoadedWithRecordEndMaterial
public import WindowTexActualRootScratchOriginHomeConsumeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual positive root opener through both absolute homes,
before seeking the independently maintained exponent header.
The distinct scratch-origin row is paid and consumed, so no
temporary tag remains to interfere with the recursive bank.
All logical records, true independent RecordEnd and header
digits are from the same actually attained configuration. -/
theorem texActualRootSelectedPositiveHomeReadyMaterial {perm guides base p h k g : Nat}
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
    let Before:=phaseSpliceTable Old Author gate 0
    let beforeSeed:=phaseSpliceOldCfg 3 oldSeed
    let Home:=texActualRootScratchOriginHomeConsumeTableMaterial (a:=TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (b:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))
    let beforeStop:=phaseSpliceNewMode (92+(F.count+11)) (2:Fin 3)
    let T:=phaseSpliceTable Before Home beforeStop 0
    let seed:=phaseSpliceOldCfg 4 beforeSeed
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    ∃ loadPaid homePaid,loadPaid≤43*N+5+(k*(20*N+4)+(16*N+3)) ∧ homePaid≤3*N+2 ∧
      let paid:=loadPaid+(4*N+1)+homePaid
      TexEpochMeasuredBankCut T seed paid (phaseSpliceNewMode ((92+(F.count+11))+3) (3:Fin 4)) ownsA ownsB ∧
      paid≤43*N+5+(k*(20*N+4)+(16*N+3))+5*N+(3*N+2) ∧
      let out:=run T seed paid
      out.headA=0 ∧ out.headB=c.headB ∧
      (∀ z,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z)=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z) j=decide (z=center j-2*Int.ofNat N)) ∧
      (∀ z,0≤z → z≤3*Int.ofNat N → stationarySlotPayload (by decide : 0<2) (out.tapeA z)=0) ∧
      (∀ i≤4*N,let z:=c.headB+Int.ofNat i;
        (∀ j,read (out.tapeB z) j=(symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
        texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
        (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (out.tapeB z) j=false) ∧
        texActualEpochRootRecordEndReadMaterial hd hh hr hg (out.tapeB z)=(if i=4*N then (1:Fin 2) else 0)) ∧
      (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (out.tapeB (c.headB+Int.ofNat i));
        rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) ∧
      (∀ z,texActualRootUnaryHeaderDigitsMaterial hd hr hg (out.tapeB z)=texActualRootUnaryHeaderDigitsMaterial hd hr hg (c.tapeB z)) :=by
  intro U low high lanes banks F V L launch Old c0 oldSeed gate Author Before beforeSeed Home beforeStop T seed gr read
  obtain ⟨loadPaid,loadBound,first,beforeBound,_,xA,xB,xPerm,xGuide,_,xColumns,xMaster,xOrigin,xHeader⟩:=
    texActualRootSelectedOriginMarkedLoadedWithRecordEndMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last c N positive entry origin
      center symbol minCenter maxCenter physical chart ownsA ownsB writesA writesB grantA grantB
  let p0:=loadPaid+(4*N+1)
  let x:=run Before beforeSeed p0
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=center last+2*Int.ofNat N:=xA
  have dB : d.headB=c.headB:=xB
  have leN : Int.ofNat (N-1)≤Int.ofNat N:=Int.ofNat_le.mpr (Nat.sub_le N 1)
  have n0 : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have afterZero : 0≤d.headA:=by
    rw [dA]
    have h:=minCenter last
    omega
  have inside : d.headA≤3*Int.ofNat N:=by
    rw [dA]
    have h:=maxCenter last
    omega
  have dOrigin (z : Int) (lo : 0≤z) (hi : z≤3*Int.ofNat N) :
      stationarySlotPayload (by decide : 0<2) (d.tapeA z)=(if z=0 then (1:Fin 2) else 0):=
    xOrigin z (by omega) hi
  have park : ownsB d.headB:=(first.visited p0 (Nat.le_refl _)).2
  have writeOrigin : writesA 0:=(grantA 0 (by omega) (by omega)).2
  obtain ⟨second,yA,yB,yTapeB,yRaw,yTag,homeBound⟩:=
    texActualRootScratchOriginHomeConsumeMaterial d rfl N afterZero inside dOrigin ownsA ownsB writesA
      (fun z lo hi=>(grantA z (by omega) hi).1) park writeOrigin
  let q0:=d.headA.toNat+1+1
  have secondCut : TexEpochMeasuredBankCut Home (phaseSpliceView (0:Fin 4) x) q0 3 ownsA ownsB:=second
  have qpos : 0<q0:=Nat.succ_pos _
  obtain ⟨cut,endEq⟩:=texEpochMeasuredBankAppend Before Home beforeSeed p0 q0 beforeStop 0 3 ownsA ownsB first secondCut qpos
  let y:=run Home (phaseSpliceView (0:Fin 4) x) q0
  let out:=run T seed (p0+q0)
  have final : out=phaseSpliceNewCfg ((92+(F.count+11))+3) y:=endEq
  have outA : out.tapeA=y.tapeA:=congrArg (fun q=>q.tapeA) final
  have outB : out.tapeB=d.tapeB:=(congrArg (fun q=>q.tapeB) final).trans yTapeB
  have deep (z : Int) : texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (out.tapeA z)=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (d.tapeA z):=by
    rw [outA]
    unfold texActualRootSelectedDeepAReadMaterial
    rw [show stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (d.tapeA z) from yRaw z]
  have actualBound : p0+q0≤43*N+5+(k*(20*N+4)+(16*N+3))+5*N+(3*N+2):=Nat.add_le_add beforeBound homeBound
  refine ⟨loadPaid,q0,loadBound,homeBound,cut,actualBound,(congrArg (fun q=>q.headA) final).trans yA,
    (congrArg (fun q=>q.headB) final).trans (yB.trans dB),?_,?_,?_,?_,?_,?_⟩
  · intro z
    exact (congrArg (texActualEpochPermanentReadMaterial EP) (deep z)).trans (xPerm z)
  · intro z lo hi j
    exact (congrFun (congrArg (texActualEpochGuideReadMaterial EG) (deep z)) j).trans (xGuide z lo hi j)
  · intro z lo hi
    change stationarySlotPayload (by decide : 0<2) (out.tapeA z)=0
    rw [outA]
    exact yTag z lo hi
  · intro i hi
    change (∀ j,read (out.tapeB (c.headB+Int.ofNat i)) j=(symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
      texEpochRecordLeftRead hg (out.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) j=false) ∧
      texActualEpochRootRecordEndReadMaterial hd hh hr hg (out.tapeB (c.headB+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0)
    rw [outB]
    exact xColumns i hi
  · intro i hi
    change (let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (out.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    rw [outB]
    exact xMaster i hi
  · intro z
    change texActualRootUnaryHeaderDigitsMaterial hd hr hg (out.tapeB z)=_
    rw [outB]
    exact xHeader z

end TwoTapes.Physical.Preparation
