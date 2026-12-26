module
public import WindowTexActualInitialLaneFrontReceiptMaterial
public import WindowTexActualInitialLaneMiddleReceiptMaterial
public import WindowTexActualInitialLaneTailReceiptMaterial
public import WindowTexActualEnlargedTrailing28AtReachedOffTrailAndRawControlMaterial
public import WindowTexActualSelectedTrailingAndInitialWindowGuideCustodyMaterial

import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Given the actual consecutive named front and middle traces (linked by the very
same reached broadcast configuration), construct the actual measured tail. The
only subsequent clocks are genuine existential clear/trailing coordinates. -/
theorem texActualInitialLaneNamedStageOffTrailAndRawControlMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (negative lastLane : Bool)
    (F0 : TexActualInitialLaneFrontTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (F : TexActualInitialLaneMiddleTraceMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (Q : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (same : F.seed=F0.broadcasted) (tailSame : Q.seed=phaseSpliceView (0:Fin 2) F.advanced)
    (A1 Dp Bc B0 mirror sign start trailing W : Int) (K N m L q used j j2 : Nat)
    (ownsA ownsB : Int→Prop)
    (front : TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F0
      A1 Dp Bc B0 K N m L q used ownsA ownsB)
    (middle : TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane F F0.seed.tapeB A1 Dp mirror sign K m L ownsA ownsB)
    (tail : TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 Dp start trailing W K N m L used j j2 ownsA ownsB)
    (Kroom : 8≤K) (mp : 0<m) (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m) (fit : used≤m)
    (beforeMark : ∀ i≤q,texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (F0.seed.tapeB (Dp+Int.ofNat i))=decide (i=q))
    (trailingEq : trailing=signedRulerAddress (Q.cleared.headB+Int.ofNat q) (texWindowTemplateBMotion (!negative)) (3*m))
    (stageEq : Q.stage=texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane G hg negative)
    (paidEq : Q.stagePaid=(q+1)+6*m+1+(4*(6*m+1)+(4*L-j2+2)))
    (writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i))
    (parentB : ∀ z,Dp≤z→z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z) :
    (∀ z,z≠trailing → texEpochLaneGuideRead G hg (Q.staged.tapeB z) lane.castSucc=
      texEpochLaneGuideRead G hg (Q.cleared.tapeB z) lane.castSucc) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (Q.staged.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (Q.cleared.tapeB z))) := by
  let v:=phaseSpliceView (0:Fin 2) Q.cleared
  have seedB : Q.seed.tapeB=F.advanced.tapeB := by rw [tailSame]; rfl
  have highEcho : Q.seed.tapeA=F0.broadcasted.tapeA := by
    rw [tailSame]
    exact middle.highAEcho.trans (congrArg Configuration.tapeA same)
  have vA : v.headA=A1 := tail.clearA
  have vB : v.headB=Dp := tail.clearB
  have vHeld (z : Int) : texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (v.tapeA z)=
      texEpochIncomingSlotProtected hp (F0.broadcasted.tapeA z) := by
    change texEpochIncomingSlotProtected hp (Q.cleared.tapeA z)=_
    rw [tail.clearAEcho]
    exact (tail.incomingHeld z).trans (congrArg (texEpochIncomingSlotProtected hp) (congrFun highEcho z))
  have two : 2*m≤L := by rw [layout]; exact Nat.mul_le_mul_right m (by omega)
  have qCap : q≤4*L := by omega
  have vMark (i : Nat) (h : i≤q) : texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (v.tapeB (Dp+Int.ofNat i))=decide (i=q) := by
    change texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane (Q.cleared.tapeB (Dp+Int.ofNat i))=_
    unfold texActualSelectedIncomingReturnedMarkMaterial texActualFirstReturnBDataMaterial texActualFirstReturnBRecordBodyMaterial
    rw [(tail.clearHeld _).1,seedB,middle.highStationRaw i (h.trans qCap)]
    exact beforeMark i h
  have extraNe : Fin.last k≠lane.castSucc := by
    intro eq
    have h:=congrArg (fun i : Fin (k+1)=>i.val) eq
    change k=lane.val at h
    omega
  have vRight (i : Nat) (h : i≤4*L) : texEpochLaneGuideRead G hg (v.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L) := by
    change texEpochLaneGuideRead G hg (Q.cleared.tapeB (Dp+Int.ofNat i)) (Fin.last k)=_
    rw [(tail.clearHeld _).2.2 _ extraNe,seedB]
    exact middle.highChart i h
  have vOrigin (i : Nat) (h : i≤6*m) : texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp
      (F0.broadcasted.tapeA (A1+Int.ofNat i))=decide (i=0) := by
    have wide : 8*m≤K*m := Nat.mul_le_mul_right m Kroom
    have total : K*m≤(N+1)*(K*m) := by simpa using Nat.mul_le_mul_right (K*m) (show 1≤N+1 by omega)
    exact front.bOrigin i (by omega)
  obtain ⟨j',jCap,jPose,cut,clock,aPose,bPose,flag,window,otherB,raw,protectedFields,guides,exterior,offTrail,rawHeld⟩:=
    texActualEnlargedTrailing28AtReachedOffTrailAndRawControlMaterial h0 hN hw ha hA hp hd hh hr E lane G hg negative v rfl
      A1 Dp K N m L q used Kroom mp layout lower upper fit vA vB vMark tail.clearChart vRight
      F0.broadcasted.tapeA vHeld front.bShortNow front.bCapNow vOrigin ownsA ownsB writesA writesB parentA parentB
  have sameCoord : Q.cleared.headB+Int.ofNat j'=Q.cleared.headB+Int.ofNat j2 := by
    have jPoseTyped : texWindowTemplateBAddress negative trailing (6*m)=Q.cleared.headB+Int.ofNat j' := by
      rw [trailingEq]; exact jPose
    exact jPoseTyped.symm.trans tail.j2Pose
  have sameJ : j'=j2 := by
    have cast : Int.ofNat j'=Int.ofNat j2 := by omega
    exact Int.ofNat_inj.mp cast
  subst j'
  refine ⟨?_,?_⟩
  · intro z h
    have offTyped : texEpochLaneGuideRead G hg
        ((run (texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane G hg negative)
        Q.stageSeed ((q+1)+6*m+1+(4*(6*m+1)+(4*L-j2+2)))).tapeB z) lane.castSucc=
      texEpochLaneGuideRead G hg (Q.cleared.tapeB z) lane.castSucc := offTrail z (by rw [trailingEq] at h; exact h)
    rw [←stageEq,←paidEq] at offTyped
    exact offTyped
  · intro z
    have rawTyped : texEpochMirrorRawControl hp hd hh hr
        (stationarySlotOld (texEpochRecordGuidePos hg)
          ((run (texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane G hg negative)
            Q.stageSeed ((q+1)+6*m+1+(4*(6*m+1)+(4*L-j2+2)))).tapeB z))=
          texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (Q.cleared.tapeB z)) := rawHeld z
    rw [←stageEq,←paidEq] at rawTyped
    exact rawTyped

end TwoTapes.Physical.Preparation
