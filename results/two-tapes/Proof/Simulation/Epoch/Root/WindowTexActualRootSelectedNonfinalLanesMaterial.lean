module
public import WindowTexActualRootSelectedLaneFoldStaticMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualRootMeasuredLaneFoldMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual physical nonfinal lane from its reached invariant.
No future lane run is given. The measured seek/stamp/load/rewind
is invoked on the physical reached input, and its actual output
updates the finite record and independent alignment fields. -/
theorem texActualRootSelectedLaneFoldStepMaterial {perm guides p b h k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool)
    (seed : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (positive : 0<N) (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (minCenter : ∀ j,-Int.ofNat (N-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (N-1))
    (initialPhysical : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (seed.tapeA z) j=(symbol j z,decide (z=center j)))
    (ruler : ∀ i<N,let w:=seed.tapeB (seed.headB+Int.ofNat i);low w=decide (i=0) ∧ high w=decide (i+1=N))
    (rulerObserver : ∀ x y,
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) x).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) y).2→
      low x=low y ∧ high x=high y)
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i≤4*N,ownsB (seed.headB+Int.ofNat i) ∧ writesB (seed.headB+Int.ofNat i))
    (lane : Fin k) (done : List (Fin k)) (fresh : lane∉done)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (entry : c.state=0)
    (fields : TexActualRootSelectedLaneFoldInvariantMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E N center symbol seed done c) :
    let T:=texActualRootSelectedLaneNonfinalBankMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E low high lane
    ∃ paid,0<paid ∧ paid≤20*N+4 ∧
      TexEpochMeasuredBankCut T (phaseSpliceView (0:Fin 13) c) paid 12 ownsA ownsB ∧
      TexActualRootSelectedLaneFoldInvariantMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E N center symbol seed (lane::done)
        (phaseSpliceView (0:Fin 2) (run T (phaseSpliceView (0:Fin 13) c) paid)) :=by
  intro T
  have leN : Int.ofNat (N-1)≤Int.ofNat N:=Int.ofNat_le.mpr (Nat.sub_le N 1)
  have safe : c.headA≤center lane:=by
    have h:=fields.aHi
    have l:=minCenter lane
    omega
  have physical (z : Int) (lo : (-3:Int)*Int.ofNat N≤z) (hi : z≤3*Int.ofNat N) :
    texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (c.tapeA z) lane=(symbol lane z,decide (z=center lane)) :=
    (congrFun (fields.permHeld z) lane).trans (initialPhysical z lo hi lane)
  have rulerNow (i : Nat) (hi : i<N) : let w:=c.tapeB (c.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N) :=by
    rw [fields.bHome]
    let z:=seed.headB+Int.ofNat i
    have held:=rulerObserver (c.tapeB z) (seed.tapeB z) (fields.rawBHeld z)
    exact ⟨held.1.trans (ruler i hi).1,held.2.trans (ruler i hi).2⟩
  have highNow (i : Nat) (hi : i≤4*N) :
      texEpochLaneGuideRead D hg (c.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N):=by
    rw [fields.bHome]
    exact fields.highChart i hi
  have leftNow (i : Nat) (hi : i≤4*N) :
      texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=0):=by
    rw [fields.bHome]
    exact fields.leftChart i hi
  have writeSource : writesA (center lane-2*Int.ofNat N) :=by
    have f:=epochStationarySourceColumn N 0 (center lane) (minCenter lane) (maxCenter lane) (by omega)
    have h : writesA (center lane-2*Int.ofNat N+Int.ofNat 0):=(grantA _ f.1 f.2).2
    change writesA (center lane-2*Int.ofNat N+0) at h
    simpa only [Int.add_zero] using h
  obtain ⟨cut,outA,outB,aFields,bFields,columns,exterior,bound⟩:=
    texActualRootSelectedLaneNonfinalMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E lane c N (center lane) (symbol lane) entry
      (minCenter lane) (maxCenter lane) positive fields.aLo safe low high rulerNow physical highNow leftNow
      ownsA ownsB writesA writesB writeSource (fun z lo hi=>(grantA z lo hi).1)
      (fun i hi=>by rw [fields.bHome]; exact grantB i hi)
  let paid:=(center lane-c.headA).toNat+1+(N+N)+(1+(8*N+1))+(4*N+1)
  have ppos : 0<paid:=Nat.succ_pos _
  have sameSeed:=texActualRootSelectedLaneNonfinalSeedMaterial c entry
  refine ⟨paid,ppos,bound,?_,?_⟩
  · rw [←sameSeed]
    exact cut
  · rw [←sameSeed]
    let out:=phaseSpliceView (0:Fin 2) (run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 4 c))) paid)
    let gr:=texEpochRecordGuidePos hg
    let permRead:=texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP
    let guideRead:=texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG
    let otherA:=texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp
    let rawB:=fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr w).2
    let left:=texEpochRecordLeftRead (b:=TexOriginalSharedFrameB p b) hg
    let highFlag:=fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>texEpochLaneGuideRead D hg w (Fin.last k)
    let otherGuide:=texEpochLaneGuideRead (b:=TexOriginalSharedFrameB p b) D hg
    let column:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    exact texActualRootLaneFoldFieldsStepMaterial N center symbol permRead guideRead otherA rawB left highFlag otherGuide column seed c out done lane fresh
      fields (minCenter lane) (maxCenter lane) outA outB aFields bFields columns exterior

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All chosen nonfinal lanes, executed on one literal finite
table. The generic fold implication is discharged by the
actual physical measured lane theorem, from the true initial
charts and leases. Every reached outcome is derived. -/
theorem texActualRootSelectedNonfinalLanesMaterial {perm guides p b h k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool)
    (seed : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (positive : 0<N) (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (minCenter : ∀ j,-Int.ofNat (N-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (N-1))
    (initialPhysical : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (seed.tapeA z) j=(symbol j z,decide (z=center j)))
    (ruler : ∀ i<N,let w:=seed.tapeB (seed.headB+Int.ofNat i);low w=decide (i=0) ∧ high w=decide (i+1=N))
    (rulerObserver : ∀ x y,
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) x).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) y).2→
      low x=low y ∧ high x=high y)
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i≤4*N,ownsB (seed.headB+Int.ofNat i) ∧ writesB (seed.headB+Int.ofNat i))
    (entry : seed.state=0)
    (aLo : (-3:Int)*Int.ofNat N≤seed.headA) (aHi : seed.headA≤-Int.ofNat N)
    (highChart : ∀ i≤4*N,texEpochLaneGuideRead D hg (seed.tapeB (seed.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (seed.tapeB (seed.headB+Int.ofNat i))=decide (i=0))
    (lanes : List (Fin k)) (distinct : lanes.Nodup) :
    let banks:=texActualRootSelectedLaneNonfinalBankMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E low high
    let F:=texActualRootLaneFoldBankMaterial banks lanes
    ∃ paid,paid≤lanes.length*(20*N+4) ∧
      TexEpochMeasuredBankCut F.table (F.enter seed) paid F.stop ownsA ownsB ∧
      TexActualRootSelectedLaneFoldInvariantMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E N center symbol seed lanes
        (phaseSpliceView (0:Fin 2) (run F.table (F.enter seed) paid)) :=by
  intro banks F
  let I:=TexActualRootSelectedLaneFoldInvariantMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E N center symbol seed
  let gr:=texEpochRecordGuidePos hg
  let permRead:=texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP
  let guideRead:=texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG
  let otherA:=texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp
  let rawB:=fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>
    (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr w).2
  let left:=texEpochRecordLeftRead (b:=TexOriginalSharedFrameB p b) hg
  let highFlag:=fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>texEpochLaneGuideRead D hg w (Fin.last k)
  let otherGuide:=texEpochLaneGuideRead (b:=TexOriginalSharedFrameB p b) D hg
  let column:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
  have initial : I [] seed:=
    texActualRootLaneFoldFieldsEmptyMaterial N center symbol permRead guideRead otherA rawB left highFlag otherGuide column seed
      aLo aHi highChart leftChart
  have nonneg : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have atA : ownsA seed.headA:=(grantA _ aLo (by omega)).1
  have atB : ownsB seed.headB:=by
    have h:=(grantB 0 (Nat.zero_le _)).1
    change ownsB (seed.headB+0) at h
    simpa only [Int.add_zero] using h
  have step (j : Fin k) (done : List (Fin k))
      (d : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
      (fresh : j∉done) (de : d.state=0) (di : I done d) :
      ∃ paid,0<paid ∧ paid≤20*N+4 ∧
        TexEpochMeasuredBankCut (banks j) (phaseSpliceView (0:Fin 13) d) paid 12 ownsA ownsB ∧
        I (j::done) (phaseSpliceView (0:Fin 2) (run (banks j) (phaseSpliceView (0:Fin 13) d) paid)):=
    texActualRootSelectedLaneFoldStepMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E low high seed N positive center symbol
      minCenter maxCenter initialPhysical ruler rulerObserver ownsA ownsB writesA writesB grantA grantB j done fresh d de di
  exact texActualRootMeasuredLaneFoldMaterial banks I seed entry initial lanes distinct (20*N+4) ownsA ownsB ⟨atA,atB⟩ step

end TwoTapes.Physical.Preparation
