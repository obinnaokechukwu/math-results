module
public import WindowTexActualSelectedInitialLaneMovingStepMaterial
public import WindowTexActualSelectedAnyLaneMeasuredRawControlMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The native causal moving step and independently measured raw-control
receipt are on one deterministic fixed physical bank. Exact two-terminal
first-hit uniqueness forces the very same physical clock. -/
theorem texActualSelectedInitialLaneMovingRawControlStepMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (A1 Bp Dp Bc B0 : Int) (K N m L s u : Nat) (q : Fin k→Nat)
    (kp : 0<k) (mp : 0<m) (up : 0<u) (uScale : u≤2*m) (header : s+1≤L) (Kroom : 8≤K)
    (scale : L=(N+2)*m) (parentPose : Dp=Bp+Int.ofNat s)
    (layout : Bc=Dp+Int.ofNat (4*L+1+(k+10+2)*m))
    (room : Dp+Int.ofNat (4*L)<Bc-2) (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (qCap : ∀ l,q l≤4*L) (qFit : ∀ l,texActualInitialLaneUsedMaterial L (q l)≤m)
    (beforeB : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (stationEnd : ∀ i≤4*L,decide (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (Dp+Int.ofNat i))))))=(1:Fin 2))=decide (i=4*L))
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i))
    (station : ∀ i≤4*L,ownsB (Dp+Int.ofNat i))
    (corridor : ∀ z,Dp≤z → z≤Bc-2 → ownsB z)
    (deposit : ∀ i<m,ownsB (B0+Int.ofNat i)∧writesB (B0+Int.ofNat i))
    (rect : ∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z)
    (parentB : ∀ z,Dp≤z → z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z)
    (lane : Fin k)
    (x : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (inv : TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB lane.val x)
    (beforeA : Int→Fin (TexActualSuccessShiftA p a))
    (moving : TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L lane.val beforeA beforeB x)
    (rawHeld : ∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z))) :
    let order:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E lane
    let comps:=fun neg=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler neg
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
    let bank:=texActualSelectedDistinctHighSignedLaneTableMaterial order (comps false) (comps true) back
    ∃ paid,0<paid ∧ paid≤(7*K+2*(k+10)+2*k+114)*L ∧
      let R:=run bank x
      ((R paid).state=texActualR6LaneForwardStopMaterial k∨(R paid).state=texActualR6LaneNegativeStopMaterial k) ∧
      (∀ t<paid,(R t).state≠texActualR6LaneForwardStopMaterial k ∧ (R t).state≠texActualR6LaneNegativeStopMaterial k) ∧
      (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧
      TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB
        (lane.val+1) (phaseSpliceView (texActualR6LaneEntryMaterial k) (R paid)) ∧
      TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L (lane.val+1) beforeA beforeB
        (phaseSpliceView (texActualR6LaneEntryMaterial k) (R paid)) ∧
      (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) ((R paid).tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z))) := by
  intro order comps back bank
  let c:=phaseSpliceView (0:Fin 13) x
  let q0:=q lane
  let p0:=2*L
  let used:=texActualInitialLaneUsedMaterial L q0
  let negative:=texActualInitialLaneReverseMaterial L q0
  have cA : c.headA=A1 := inv.headA
  have cB : c.headB=Dp := inv.headB
  have oldMirror (z : Int) (lo : Dp≤z) (hi : z≤Bc-2) : texEpochMirrorHighMarker G hg (c.tapeB z)=decide (z=Bc-2) := by
    rw [show c.tapeB=x.tapeB from rfl,inv.mirror z lo hi,ite_eq_right (Nat.ne_of_lt lane.isLt)]
  have actualEnd (i : Nat) (h : i≤4*L) : decide (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Dp+Int.ofNat i))))))=(1:Fin 2))=decide (i=4*L) := by
    rw [show c.tapeB=x.tapeB from rfl,inv.stationRaw i h]
    exact stationEnd i h
  have actualMark (i : Nat) (h : i≤max p0 q0) :
      texEpochLaneGuideRead G hg (c.tapeB (Dp+Int.ofNat i)) lane.castSucc=decide (i=p0) ∧
      texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane (c.tapeB (Dp+Int.ofNat i))=decide (i=q0) := inv.future lane le_rfl i h
  obtain ⟨paid,paidPos,paidCap,hit,first,visits,nextInv,nextMoving⟩:=
    texActualSelectedInitialLaneMovingStepMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
      A1 Bp Dp Bc B0 K N m L s u q kp mp up uScale header Kroom scale parentPose layout room shortHigh
      qCap qFit beforeB stationEnd ownsA ownsB writesA writesB parentA station corridor deposit rect parentB lane x inv beforeA moving
  obtain ⟨rawPaid,rawHit,rawFirst,rawEnd⟩:=
    texActualSelectedAnyLaneMeasuredRawControlMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler c rfl
      A1 Dp Bc B0 cA cB K N m L q0 mp Kroom scale (qCap lane) layout room shortHigh inv.short inv.firstHigh inv.origin
      inv.whole inv.sentinel oldMirror inv.bShort ownsA ownsB writesA writesB parentA station corridor deposit Bp s u kp up uScale
      header parentPose inv.stationLeft actualEnd inv.wLeft inv.wHigh rect parentB (qFit lane) actualMark
  let nMode:=texActualR6LaneSuffixCountMaterial k
  let seed:=phaseSpliceOldCfg nMode (phaseSpliceOldCfg nMode c)
  have seedEq : seed=x := by
    cases x with
    | mk st tapeA tapeB headA headB =>
      have stateEq : st=texActualR6LaneEntryMaterial k := inv.entry
      subst st
      rfl
  have rawHitTyped : (run bank seed rawPaid).state=texActualR6LaneForwardStopMaterial k∨
      (run bank seed rawPaid).state=texActualR6LaneNegativeStopMaterial k := rawHit
  have rawFirstTyped : ∀ t<rawPaid,(run bank seed t).state≠texActualR6LaneForwardStopMaterial k ∧
      (run bank seed t).state≠texActualR6LaneNegativeStopMaterial k := rawFirst
  rw [seedEq] at rawHitTyped rawFirstTyped
  have clockEq : rawPaid=paid := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro earlier
      rcases hit with hit|hit
      · exact (rawFirstTyped paid earlier).1 hit
      · exact (rawFirstTyped paid earlier).2 hit
    · apply Nat.le_of_not_gt
      intro earlier
      rcases rawHitTyped with hit|hit
      · exact (first rawPaid earlier).1 hit
      · exact (first rawPaid earlier).2 hit
  have rawTyped (z : Int) : texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg)
      ((run bank seed rawPaid).tapeB z))=texEpochMirrorRawControl hp hd hh hr
        (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) := rawEnd z
  rw [seedEq,clockEq] at rawTyped
  refine ⟨paid,paidPos,paidCap,hit,first,visits,nextInv,nextMoving,?_⟩
  intro z
  exact (rawTyped z).trans (rawHeld z)

end TwoTapes.Physical.Preparation
