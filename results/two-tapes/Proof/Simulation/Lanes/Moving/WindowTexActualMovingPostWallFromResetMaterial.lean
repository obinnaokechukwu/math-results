module
public import WindowTexActualR6ConcreteMovingPostBanksMaterial
public import WindowTexActualConcreteCountdownNormalizedObserversMaterial
public import WindowTexOriginalActualWritebackInitialWall
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual countdown bank's same reached physical configuration,
not an independent input chart. The concrete nine-bank factory carries
the real dedicated arithmetic and scratch lens. -/
def texActualConcreteMovingPostResetReachedMaterial {p a b k g r : Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1) → Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (base:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (paid:Nat) :
    Configuration 17 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let post:=texActualR6ConcreteMovingPostBanksMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
  run post.countdown (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 base)))) paid

/-- The original local initial-wall run from the actual reached reset
configuration. All three physical guide predicates come from the
pre-reset word and the genuine normalized scratch preservation of
that measured reset, not independently supplied future observations. -/
theorem texActualMovingPostWallFromResetMaterial {p a b k g r : Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1) → Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (base:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (resetPaid:Nat) (A1 ALo D0 W:Int) (L m:Nat) (mp:0<m)
    (layout:W=D0+Int.ofNat (4*L)+1) (near:W≤ALo)
    (resetA:(texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid).headA=A1)
    (resetB:(texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid).headB=ALo)
    (resetHeld: let G:=texCanonicalActualCountdownLens hk hg b0 hc hb hp hB hd hh hr E
      let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
      ∀ v,G.oldWord (mid.tapeB v)=G.oldWord (base.tapeB v))
    (left:∀ v,W≤v → v≤ALo → texEpochRecordLeftRead hg (base.tapeB v)=decide (v=W))
    (wall:∀ v,W≤v → v≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (base.tapeB v) (Fin.last k)=decide (v=W+Int.ofNat (6*m)))
    (station:∀ v,D0≤v → v≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (base.tapeB v) (Fin.last k)=decide (v=D0+Int.ofNat (4*L)))
    (ownsA ownsB writesB : Int → Prop) (park:ownsA A1)
    (lease:∀ v,D0≤v → (v≤ALo∨v≤W+Int.ofNat (6*m)) → ownsB v)
    (grant:writesB (D0+Int.ofNat (4*L))) :
    let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
    let resetView:=phaseSpliceView (0:Fin 2) mid
    let seek:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) (texEpochRecordLeftRead hg)
    let crossLeft:=texOriginalActualRetainedLeaveLocalWLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexFixedArithFullB p b)
    let erase:=texOriginalActualStationaryEdgeTable (a:=TexActualSuccessShiftA p a) D hg false
    let crossRight:=texOriginalActualRetainedLeaveStationaryEdge (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexFixedArithFullB p b)
    let wallSeek:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    let p4:=phaseSpliceTable seek crossLeft (1:Fin 2) (0:Fin 2)
    let p6:=phaseSpliceTable p4 erase (3:Fin 4) (0:Fin 2)
    let p8:=phaseSpliceTable p6 crossRight (5:Fin 6) (0:Fin 2)
    let T:=phaseSpliceTable p8 wallSeek (7:Fin 8) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 resetView)))
    let paid:=(resetView.headB-W).toNat+1+1+1+1+(6*m+1)
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=9 ∧ y.headA=resetView.headA ∧ y.headB=W+Int.ofNat (6*m) ∧ y.tapeA=resetView.tapeA ∧
    (∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (y.tapeB z) (Fin.last k)=false) ∧
    (∀ z,z≠D0+Int.ofNat (4*L) → y.tapeB z=resetView.tapeB z) ∧
    (∀ z,∀ j,j≠Fin.last k → texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (resetView.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (resetView.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (resetView.tapeB z)) := by
  intro mid resetView seek crossLeft erase crossRight wallSeek p4 p6 p8 T seed paid R y
  have zA:resetView.headA=A1:=resetA
  have zB:resetView.headB=ALo:=resetB
  have held(v:Int):=texActualConcreteCountdownNormalizedObserversMaterial hk hg b0 hc hb hp hB hd hh hr E
    (resetView.tapeB v) (base.tapeB v) (resetHeld v)
  have payload(v:Int):stationarySlotPayload (texEpochRecordGuidePos hg) (resetView.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (base.tapeB v):=
    (held v).2.2.2.2.2.1
  have leftSame(v:Int):texEpochRecordLeftRead hg (resetView.tapeB v)=texEpochRecordLeftRead hg (base.tapeB v):=
    (held v).2.2.2.2.1
  have guideSame(v:Int):texEpochLaneGuideRead D hg (resetView.tapeB v) (Fin.last k)=texEpochLaneGuideRead D hg (base.tapeB v) (Fin.last k):=by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [payload v]
  exact texOriginalActualWritebackInitialWall D hg resetView rfl D0 W L m mp layout (by rw [zB]; exact near)
    (fun v lo hi=>(leftSame v).trans (left v lo (by rw [←zB]; exact hi)))
    (fun v lo hi=>(guideSame v).trans (wall v lo hi))
    (fun v lo hi=>(guideSame v).trans (station v lo hi))
    ownsA ownsB writesB (by rw [zA]; exact park)
    (fun v lo hi=>lease v lo (by rw [←zB]; exact hi)) grant

end TwoTapes.Physical.Preparation
