module
public import WindowTexActualSelectedFirstDisplacementMirrorMaterial
public import WindowTexActualSelectedSlotOneRepositionMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The first four literal rows of original Reflect36: genuine
selected displacement mirror2 and simultaneous A-left/B-right
short rewind2. The actual mirrored B template remains in
the same B short band; both heads reach the original positions. -/
def texActualSelectedFirstReflectRewindTableMaterial {a p b k g r : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (filler : Fin g) :
    Table 4 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let mirror:=texActualSelectedFirstDisplacementMirrorTableMaterial hp ha hA hd hh hr E lane hg filler
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) low .left .right false
  phaseSpliceTable mirror rewind (1:Fin 2) (0:Fin 2)

/-- Actual paid mirror+rewind through its true first cut, exact
2m charge; A raw word and all B control/guide/other lanes and
the exterior of the short band remain physically held. -/
theorem texActualSelectedFirstReflectRewindMeasuredMaterial {a p b k g r : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (filler : Fin g)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (B0 : Int) (m used : Nat) (mp : 0<m) (fit : used≤m) (entry : c.state=0)
    (atHigh : c.headB=B0+Int.ofNat (m-1))
    (template : ∀ i<m,let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
      let w:=c.tapeA (c.headA+Int.ofNat i)
      F.pref w=decide (i<used) ∧ F.cap w=decide (i+1=m))
    (shortLow : ∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA (c.tapeA (c.headA+Int.ofNat i)))=decide (i=0))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i) ∧ writesB (B0+Int.ofNat i)) :
    let T:=texActualSelectedFirstReflectRewindTableMaterial hp ha hA hd hh hr E lane hg filler
    let seed:=phaseSpliceOldCfg 2 c
    let paid:=m+m
    let y:=run T seed paid
    let field:=fun w j=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    TexEpochMeasuredBankCut T seed paid 3 ownsA ownsB ∧
    y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    (∀ i<m,field (y.tapeB (B0+Int.ofNat (m-1-i))) lane=(filler,decide (i<used))) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ j≠lane,∀ z,field (y.tapeB z) j=field (c.tapeB z) j) ∧
    (∀ z,(∀ i<m,z≠B0+Int.ofNat i)→y.tapeB z=c.tapeB z) := by
  intro T seed paid y field
  let mirror:=texActualSelectedFirstDisplacementMirrorTableMaterial hp ha hA hd hh hr E lane hg filler
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) low .left .right false
  let mid:=run mirror c m
  let next:=phaseSpliceView (0:Fin 2) mid
  obtain ⟨early,hit,atA,atB,heldA,ink,raw,guide,visits,other,outside⟩:=
    texActualSelectedFirstDisplacementMirrorMeasuredMaterial hp ha hA hd hh hr E lane hg filler c B0 m used mp fit entry atHigh
      template ownsA ownsB writesB leaseA leaseB
  have first : TexEpochMeasuredBankCut mirror c m 1 ownsA ownsB := by
    refine ⟨?_,hit,visits⟩
    intro t ht no
    have live : (run mirror c t).state=0 := early t ht
    rw [live] at no
    exact (by decide : (0:Fin 2)≠1) no
  have nextA : next.headA=c.headA+Int.ofNat (m-1) := atA
  have nextB : next.headB=B0 := atB
  have nextTape : next.tapeA=c.tapeA := heldA
  have short (i : Nat) (hi : i<m) : low (next.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    rw [nextTape]
    exact shortLow i hi
  have bLease (i : Nat) (hi : i≤m-1) : ownsB (signedRulerAddress next.headB .right i) := by
    rw [nextB]
    simpa only [signedRulerAddress,Motion.delta,Int.one_mul] using (leaseB i (by omega)).1
  have measured:=texActualSlotOneShortPairRewindMaterial low .right next c.headA m mp rfl nextA short ownsA ownsB leaseA bLease
  have second : TexEpochMeasuredBankCut rewind next m 1 ownsA ownsB :=
    ⟨measured.1,congrArg Configuration.state measured.2.1,measured.2.2⟩
  obtain ⟨whole,finish⟩:=texEpochMeasuredBankAppend mirror rewind c m m 1 0 1 ownsA ownsB first second mp
  have endEq : y=⟨3,c.tapeA,mid.tapeB,c.headA,c.headB⟩ := by
    change run (phaseSpliceTable mirror rewind (1:Fin 2) (0:Fin 2)) (phaseSpliceOldCfg 2 c) (m+m)=_
    rw [finish,measured.2.1,nextTape,nextB]
    change (⟨3,c.tapeA,mid.tapeB,c.headA,signedRulerAddress B0 .right (m-1)⟩ :
      Configuration 4 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))=_
    rw [atHigh]
    simp only [signedRulerAddress,Motion.delta,Int.one_mul]
  have stop : phaseSpliceNewMode 2 (1:Fin 2)=(3:Fin 4) := by decide
  rw [stop] at whole
  refine ⟨whole,congrArg Configuration.headA endEq,congrArg Configuration.headB endEq,congrArg Configuration.tapeA endEq,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [endEq]
    exact ink i hi
  · intro z
    rw [endEq]
    exact raw m le_rfl z
  · intro z
    rw [endEq]
    exact guide m z
  · intro j hj z
    rw [endEq]
    exact other j hj z
  · intro z off
    rw [endEq]
    exact outside m le_rfl z off

end TwoTapes.Physical.Preparation
