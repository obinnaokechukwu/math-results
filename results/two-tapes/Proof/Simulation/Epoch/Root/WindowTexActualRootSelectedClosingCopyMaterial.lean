module
public import WindowTexActualRootSelectedClosingCopyBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Single measured root closing prefix through all physical
copyback lanes, including fresh origin author. The only
auxiliary write is the independent outer scratch bit. -/
theorem texActualRootSelectedClosingCopyMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool)
    (seed : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (center : Fin k → Int) (value : Fin k → Int → Fin g×Bool)
    (minCenter : ∀ j,-Int.ofNat (N-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (N-1))
    (guideChart : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (seed.tapeA z) j=decide (z=center j-2*Int.ofNat N))
    (endChart : ∀ i≤4*N,texActualEpochRootRecordEndReadMaterial hd hh hr hg (seed.tapeB (seed.headB+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (seed.tapeB (seed.headB+Int.ofNat i))=decide (i=0))
    (columns : ∀ i≤4*N,∀ j,texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E (seed.tapeB (seed.headB+Int.ofNat i)) j=
      value j (center j-2*Int.ofNat N+Int.ofNat i))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z∧writesA z)
    (grantB : ∀ i≤4*N,ownsB (seed.headB+Int.ofNat i))
    (tracks : 0<k) (entry : seed.state=0) (aHome : seed.headA=0) (positive : 0<N)
    (ruler : ∀ i<N,let w:=seed.tapeB (seed.headB+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=N)) :
    let G:=texActualRootSelectedClosingCopyBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E low high
    ∃ paid,paid≤14*N+2+k*(18*N+3) ∧
      TexEpochMeasuredBankCut G.table (G.enter seed) paid G.stop ownsA ownsB ∧
      let out:=run G.table (G.enter seed) paid
      0≤out.headA ∧ out.headA≤3*Int.ofNat N ∧ out.headB=seed.headB ∧ out.tapeB=seed.tapeB ∧
      (∀ z,0≤z → z≤3*Int.ofNat N →
        stationarySlotPayload (by decide : 0<2) (out.tapeA z)=(if z=0 then (1:Fin 2) else 0)) ∧
      (∀ z,texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (seed.tapeA z)) ∧
      (∀ j,∀ i≤4*N,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
        (out.tapeA (center j-2*Int.ofNat N+Int.ofNat i)) j=value j (center j-2*Int.ofNat N+Int.ofNat i)) ∧
      (∀ j z,z<center j-2*Int.ofNat N ∨ center j-2*Int.ofNat N+Int.ofNat (4*N)<z →
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (seed.tapeA z) j) :=by
  intro G
  let U:=texActualRootCloseOriginPrepareTableMaterial (a:=TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) low high
  let M:=texActualRootLeftMeterFoldBankMaterial (a:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) low high [false,true]
  let p0:=4*N+((6*N+1)+4*N+1)
  let rawSeed:=phaseSpliceOldCfg 28 (M.enter seed)
  let c0:=phaseSpliceView (0:Fin 38) seed
  have seedEq : rawSeed=c0:=by
    change (⟨phaseSpliceOldMode 28 (phaseSpliceOldMode 4 (phaseSpliceOldMode 4 seed.state)),
      seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩ : Configuration 38 _ _)=_
    rw [entry]
    rfl
  obtain ⟨first,xA,xB,xTapeB,xRaw,xTag,paidEq⟩:=
    texActualRootCloseOriginPrepareMaterial low high seed N positive entry aHome ruler ownsA ownsB writesA grantA
      (fun i hi=>grantB i (by omega))
  have firstCut : TexEpochMeasuredBankCut U rawSeed p0 37 ownsA ownsB:=first
  let x:=run U rawSeed p0
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=0:=xA
  have dB : d.headB=seed.headB:=xB
  have dTapeB : d.tapeB=seed.tapeB:=xTapeB
  have dRaw (z : Int) : stationarySlotOld (by decide : 0<2) (d.tapeA z)=stationarySlotOld (by decide : 0<2) (seed.tapeA z):=xRaw z
  have dPermanent (z : Int) : texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (d.tapeA z)=
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (seed.tapeA z):=by
    unfold texActualRootSelectedPermanentReadMaterial texActualRootSelectedDeepAReadMaterial
    rw [dRaw z]
  have dGuide (z : Int) : texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (d.tapeA z)=
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (seed.tapeA z):=by
    unfold texActualRootSelectedGuideReadMaterial texActualRootSelectedDeepAReadMaterial
    rw [dRaw z]
  obtain ⟨copyPaid,bound,second,yLo,yHi,yB,yTapeB,yKeep,yColumns,yOutside⟩:=
    texActualRootSelectedCloseAllLanesMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E d N center value minCenter maxCenter
      (fun z lo hi j=>(congrFun (dGuide z) j).trans (guideChart z lo hi j))
      (fun i hi=>by rw [dTapeB,dB]; exact endChart i hi)
      (fun i hi=>by rw [dTapeB,dB]; exact leftChart i hi)
      (fun i hi j=>by rw [dTapeB,dB]; exact columns i hi j)
      ownsA ownsB writesA grantA (fun i hi=>by rw [dB]; exact grantB i hi) rfl
      (by rw [dA]) (by rw [dA]; have nNonneg : 0≤Int.ofNat N:=Int.natCast_nonneg N; omega)
  let banks:=texActualRootSelectedCloseLaneBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E
  let lanes:=List.finRange k
  let F:=texActualRootCloseFoldBankMaterial banks lanes
  let atEntry:=texActualRootCloseFoldEntryMaterial banks lanes
  have view : F.enter d=phaseSpliceView atEntry x:=
    texActualRootCloseFoldEntryViewMaterial banks lanes d rfl
  have first' : TexEpochMeasuredBankCut U c0 p0 37 ownsA ownsB:=by rw [←seedEq]; exact firstCut
  have copyPos : 0<copyPaid:=by
    by_contra neg
    have zero : copyPaid=0:=by omega
    have atStop:=second.hit
    rw [zero] at atStop
    change (F.enter d).state=F.stop at atStop
    rw [texActualRootCloseFoldEntryViewMaterial banks lanes d rfl] at atStop
    have bad : 0=F.stop.val:=congrArg Fin.val atStop
    have lengthPos : 0<lanes.length:=by rw [show lanes.length=k from List.length_finRange]; exact tracks
    have stopPos : 0<F.stop.val:=texActualRootCloseFoldStopPositiveMaterial banks lanes lengthPos
    exact (Nat.ne_of_gt stopPos) bad.symm
  have secondCut : TexEpochMeasuredBankCut F.table (phaseSpliceView atEntry (run U c0 p0)) copyPaid F.stop ownsA ownsB:=by
    rw [←seedEq,←view]
    exact second
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend U F.table c0 p0 copyPaid 37 atEntry F.stop ownsA ownsB first' secondCut copyPos
  let y:=run F.table (F.enter d) copyPaid
  let out:=run G.table (G.enter seed) (p0+copyPaid)
  have final : out=phaseSpliceNewCfg 38 y:=by
    change out=phaseSpliceNewCfg 38 (run F.table (F.enter d) copyPaid)
    rw [view]
    have hx : x=run U c0 p0:=congrArg (fun z=>run U z p0) seedEq
    rw [hx]
    exact last
  have sameA : out.tapeA=y.tapeA:=congrArg (fun q=>q.tapeA) final
  refine ⟨p0+copyPaid,?_,cut,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have e : p0=14*N+2:=paidEq
    rw [e]
    exact Nat.add_le_add_left bound _
  · change 0≤out.headA
    rw [final]
    exact yLo
  · change out.headA≤3*Int.ofNat N
    rw [final]
    exact yHi
  · exact (congrArg (fun q=>q.headB) final).trans (yB.trans dB)
  · exact (congrArg (fun q=>q.tapeB) final).trans (yTapeB.trans dTapeB)
  · intro z lo hi
    change stationarySlotPayload (by decide : 0<2) (out.tapeA z)=_
    rw [sameA]
    have tag:=congrArg Prod.fst (yKeep z).2
    have nNonneg : 0≤Int.ofNat N:=Int.natCast_nonneg N
    exact tag.trans (xTag z (by omega) hi)
  · intro z
    change texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=_
    rw [sameA]
    exact (yKeep z).1.trans (dGuide z)
  · intro j i hi
    change texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA (center j-2*Int.ofNat N+Int.ofNat i)) j=_
    rw [sameA]
    exact yColumns j i hi
  · intro j z outside
    change texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=_
    rw [sameA]
    exact (yOutside j z outside).trans (congrFun (dPermanent z) j)

end TwoTapes.Physical.Preparation
