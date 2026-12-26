module
public import WindowTexActualRootSelectedLaneNonfinalMaterial
public import WindowTexActualRootLaneFoldFieldsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal fixed selected nonfinal thirteen-mode physical bank,
shared between local measured leaf and the finite all-track fold. -/
def texActualRootSelectedLaneNonfinalBankMaterial {perm guides p b h k g : Nat}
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
    Table 13 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  let readA:=fun w=>texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP w lane
  let U:=texActualRootSelectedAlignmentStampTableMaterial h0 hN hw ha hA hp (b:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) EG lane
  let V:=texActualRootSelectedLaneLoadTableMaterial hp hd hh hr hg D E lane false readA
  let W:=phaseSpliceTable U V 1 0
  let Q:=texActualRootLaneSeekMeterTableMaterial (fun w=>(readA w).2) low high
  let L:=phaseSpliceTable Q W 5 0
  let R:=texActualRootStationaryPairedRewindTableMaterial (a:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) (b:=TexOriginalSharedFrameB p b) hg
  phaseSpliceTable L R 10 0

/-- Same chosen physical codecs as the actual local leaf.
The packed observer's protected tail is the master/record
metadata, not a presumed new permanent field. -/
abbrev TexActualRootSelectedLaneFoldInvariantMaterial {perm guides p b h k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (N : Nat) (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (seed : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) :=
  let gr:=texEpochRecordGuidePos hg
  let perm:=texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP
  let guide:=texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG
  let otherA:=texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp
  let rawB:=fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>
    (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr w).2
  let left:=texEpochRecordLeftRead (b:=TexOriginalSharedFrameB p b) hg
  let high:=fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>texEpochLaneGuideRead D hg w (Fin.last k)
  let otherGuide:=texEpochLaneGuideRead (b:=TexOriginalSharedFrameB p b) D hg
  let column:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
  TexActualRootLaneFoldFieldsMaterial N center symbol perm guide otherA rawB left high otherGuide column seed

theorem texActualRootSelectedLaneNonfinalSeedMaterial {a b : Nat}
    (c : Configuration 2 a b) (entry : c.state=0) :
    phaseSpliceOldCfg 2 (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 4 c))=phaseSpliceView (0:Fin 13) c :=by
  change (⟨phaseSpliceOldMode 2 (phaseSpliceOldMode 5 (phaseSpliceOldMode 4 c.state)),c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration 13 a b)=_
  rw [entry]; rfl

end TwoTapes.Physical.Preparation
