module
public import WindowTexActualRootSelectedNonfinalLanesMaterial
public import WindowTexActualRootLaneFoldFinalFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal final eleven-mode bank, no paired rewind: the
actual last load consumes the temporary high and reaches the
physical right endpoint for the separate RecordEnd author. -/
def texActualRootSelectedLaneFinalBankMaterial {perm guides p b h k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool) (lane : Fin k) :
    Table 11 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  let readA:=fun w=>texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP w lane
  let U:=texActualRootSelectedAlignmentStampTableMaterial h0 hN hw ha hA hp (b:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) EG lane
  let V:=texActualRootSelectedLaneLoadTableMaterial hp hd hh hr hg D E lane true readA
  let W:=phaseSpliceTable U V 1 0
  let Q:=texActualRootLaneSeekMeterTableMaterial (fun w=>(readA w).2) low high
  phaseSpliceTable Q W 5 0

/-- The full fixed physical list, every other track exactly
once followed by the chosen last track. All input columns are
actually loaded from A, alignment guides are paid writes, and
B ends at D0+4N with its independent left guide intact. -/
theorem texActualRootSelectedAllLanesMaterial {perm guides p b h k g : Nat}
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
    (last : Fin k)
    (guideFresh : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG (seed.tapeA z) j=false) :
    let lanes:=(List.finRange k).filter (fun j=>decide (j≠last))
    let banks:=texActualRootSelectedLaneNonfinalBankMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E low high
    let F:=texActualRootLaneFoldBankMaterial banks lanes
    let V:=texActualRootSelectedLaneFinalBankMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E low high last
    let T:=phaseSpliceTable F.table V F.stop 0
    let c0:=phaseSpliceOldCfg 11 (F.enter seed)
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    ∃ paid,paid≤k*(20*N+4)+(16*N+3) ∧
      TexEpochMeasuredBankCut T c0 paid (phaseSpliceNewMode F.count 10) ownsA ownsB ∧
      let out:=run T c0 paid
      out.headA=center last+2*Int.ofNat N ∧ out.headB=seed.headB+Int.ofNat (4*N) ∧
      (∀ z,texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (out.tapeA z)=
        texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (seed.tapeA z) ∧
        texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp (out.tapeA z)=
          texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp (seed.tapeA z)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
        texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG (out.tapeA z) j=decide (z=center j-2*Int.ofNat N)) ∧
      (∀ z,(texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (seed.tapeB z)).2 ∧
        texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (seed.tapeB z) ∧
        ∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB z) j=texEpochLaneGuideRead D hg (seed.tapeB z) j) ∧
      (∀ i≤4*N,let z:=seed.headB+Int.ofNat i;
        (∀ j,read (out.tapeB z) j=(symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
        texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
        texEpochLaneGuideRead D hg (out.tapeB z) (Fin.last k)=false) ∧
      (∀ z,z<seed.headB ∨ seed.headB+Int.ofNat (4*N)<z → out.tapeB z=seed.tapeB z) :=by
  intro lanes banks F V T c0 gr read
  have distinct : lanes.Nodup:=List.Pairwise.filter (fun j : Fin k=>decide (j≠last)) (List.nodup_finRange k)
  have others (j : Fin k) (ne : j≠last) : j∈lanes:=
    List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true_eq.mpr ne⟩
  have nLanes : lanes.length≤k:=by
    have h:=List.length_filter_le (fun j : Fin k=>decide (j≠last)) (List.finRange k)
    rw [List.length_finRange] at h
    exact h
  obtain ⟨beforePaid,beforeBound,first,fields⟩:=texActualRootSelectedNonfinalLanesMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E low high
    seed N positive center symbol minCenter maxCenter initialPhysical ruler rulerObserver ownsA ownsB writesA writesB grantA grantB
    entry aLo aHi highChart leftChart lanes distinct
  let x:=run F.table (F.enter seed) beforePaid
  let d:=phaseSpliceView (0:Fin 2) x
  have dFields : TexActualRootSelectedLaneFoldInvariantMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E N center symbol seed lanes d:=fields
  have leN : Int.ofNat (N-1)≤Int.ofNat N:=Int.ofNat_le.mpr (Nat.sub_le N 1)
  have before : d.headA≤center last:=by
    have h:=dFields.aHi
    have m:=minCenter last
    omega
  have physical (z : Int) (lo : (-3:Int)*Int.ofNat N≤z) (hi : z≤3*Int.ofNat N) :
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (d.tapeA z) last=(symbol last z,decide (z=center last)):=
    (congrFun (dFields.permHeld z) last).trans (initialPhysical z lo hi last)
  have rulerNow (i : Nat) (hi : i<N) : let w:=d.tapeB (d.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N) :=by
    rw [dFields.bHome]
    let z:=seed.headB+Int.ofNat i
    have held:=rulerObserver (d.tapeB z) (seed.tapeB z) (dFields.rawBHeld z)
    exact ⟨held.1.trans (ruler i hi).1,held.2.trans (ruler i hi).2⟩
  have highNow (i : Nat) (hi : i≤4*N) :
      texEpochLaneGuideRead D hg (d.tapeB (d.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N):=by
    rw [dFields.bHome]
    exact dFields.highChart i hi
  have leftNow (i : Nat) (hi : i≤4*N) :
      texEpochRecordLeftRead hg (d.tapeB (d.headB+Int.ofNat i))=decide (i=0):=by
    rw [dFields.bHome]
    exact dFields.leftChart i hi
  have writeSource : writesA (center last-2*Int.ofNat N) :=by
    have f:=epochStationarySourceColumn N 0 (center last) (minCenter last) (maxCenter last) (by omega)
    have h : writesA (center last-2*Int.ofNat N+Int.ofNat 0):=(grantA _ f.1 f.2).2
    change writesA (center last-2*Int.ofNat N+0) at h
    simpa only [Int.add_zero] using h
  obtain ⟨second,yA,yB,yAF,yBF,yCols,yExt,localBound⟩:=
    texActualRootSelectedLaneSeekStampLoadMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E last true d N (center last) (symbol last) rfl
      (minCenter last) (maxCenter last) positive dFields.aLo before low high rulerNow physical highNow leftNow
      ownsA ownsB writesA writesB writeSource (fun z lo hi=>(grantA z lo hi).1)
      (fun i hi=>by rw [dFields.bHome]; exact grantB i hi)
  let localPaid:=(center last-d.headA).toNat+1+(N+N)+(1+(8*N+1))
  have localPos : 0<localPaid:=Nat.succ_pos _
  have secondCut : TexEpochMeasuredBankCut V (phaseSpliceView (0:Fin 11) x) localPaid 10 ownsA ownsB:=second
  obtain ⟨cut,endEq⟩:=texEpochMeasuredBankAppend F.table V (F.enter seed) beforePaid localPaid F.stop 0 10
    ownsA ownsB first secondCut localPos
  let y:=phaseSpliceView (0:Fin 2) (run V (phaseSpliceView (0:Fin 11) x) localPaid)
  let out:=run T c0 (beforePaid+localPaid)
  have final : out=phaseSpliceNewCfg F.count (run V (phaseSpliceView (0:Fin 11) x) localPaid):=endEq
  have sameA : out.tapeA=y.tapeA:=congrArg (fun q=>q.tapeA) final
  have sameB : out.tapeB=y.tapeB:=congrArg (fun q=>q.tapeB) final
  let permRead:=texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP
  let guideRead:=texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG
  let otherA:=texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp
  let rawB:=fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>
    (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr w).2
  let left:=texEpochRecordLeftRead (b:=TexOriginalSharedFrameB p b) hg
  let highFlag:=fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>texEpochLaneGuideRead D hg w (Fin.last k)
  let otherGuide:=texEpochLaneGuideRead (b:=TexOriginalSharedFrameB p b) D hg
  obtain ⟨aFinal,guideFinal,bFinal,colFinal,exterior⟩:=
    texActualRootLaneFoldFinalFieldsMaterial N center symbol permRead guideRead otherA rawB left highFlag otherGuide read
      seed d y lanes last others dFields guideFresh yAF yBF yCols yExt
  have timeBound : beforePaid+localPaid≤k*(20*N+4)+(16*N+3):=
    Nat.add_le_add (beforeBound.trans (Nat.mul_le_mul_right _ nLanes)) localBound
  refine ⟨beforePaid+localPaid,timeBound,cut,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (congrArg (fun q=>q.headA) final).trans yA
  · change out.headB=seed.headB+Int.ofNat (4*N)
    exact (congrArg (fun q=>q.headB) final).trans (yB.trans (congrArg (fun z=>z+Int.ofNat (4*N)) dFields.bHome))
  · intro z
    rw [sameA]
    exact aFinal z
  · intro z lo hi j
    rw [sameA]
    exact guideFinal z lo hi j
  · intro z
    rw [sameB]
    exact bFinal z
  · intro i hi
    rw [sameB]
    exact colFinal i hi
  · intro z hz
    rw [sameB]
    exact exterior z hz

end TwoTapes.Physical.Preparation
