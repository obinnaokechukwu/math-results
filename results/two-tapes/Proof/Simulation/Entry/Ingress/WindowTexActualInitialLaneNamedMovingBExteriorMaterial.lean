module
public import WindowTexActualInitialLaneFrontReceiptMaterial
public import WindowTexActualInitialLaneMiddleReceiptMaterial
public import WindowTexActualInitialLaneTailReceiptMaterial

import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Given the actual consecutive named front and middle traces (linked by the very
same reached broadcast configuration), construct the actual measured tail. The
only subsequent clocks are genuine existential clear/trailing coordinates. -/
theorem texActualInitialLaneNamedMovingBExteriorMaterial {p a b k g r : Nat}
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
    (shortHigh : B0+Int.ofNat (m-1)=mirror)
    (adjacent : W=Dp+Int.ofNat (4*L+1))
    (signLo : W+Int.ofNat (6*m)<sign) (signHi : sign<mirror)
    (trailCap : trailing≤Dp+Int.ofNat (4*L))
    (stageOffTrail : ∀ z,z≠trailing → texEpochLaneGuideRead G hg (Q.staged.tapeB z) lane.castSucc=
      texEpochLaneGuideRead G hg (Q.cleared.tapeB z) lane.castSucc) :
    let H:=W+Int.ofNat (6*m)
    (∀ l : Fin k,texEpochLaneGuideRead G hg (Q.returned.tapeB H) l.castSucc=
      texEpochLaneGuideRead G hg (F0.seed.tapeB H) l.castSucc) ∧
    (∀ z,mirror<z → Q.returned.tapeB z=F0.seed.tapeB z) := by
  intro H
  have seedB : Q.seed.tapeB=F.advanced.tapeB := by rw [tailSame]; rfl
  have cleanEq : F.seed.tapeB=F0.reflected.tapeB := by rw [same]; exact front.bEcho
  have finalEcho : Q.returned.tapeB=Q.staged.tapeB := congrArg Configuration.tapeB tail.backPose
  have stationW : Dp+Int.ofNat (4*L)<W := by
    rw [adjacent]
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (Nat.lt_succ_self _)) Dp
  have WtoH : W≤H := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have stationH : Dp+Int.ofNat (4*L)<H := stationW.trans_le WtoH
  have Hmirror : H<mirror := signLo.trans signHi
  have awayD (z : Int) (h : Dp+Int.ofNat (4*L)<z) (i : Nat) (hi : i≤4*L) : z≠Dp+Int.ofNat i :=
    ne_of_gt ((Int.add_le_add_left (Int.ofNat_le.mpr hi) Dp).trans_lt h)
  have beforeH : Q.cleared.tapeB H=F0.reflected.tapeB H := by
    rw [tail.clearExterior H (awayD H stationH),seedB,middle.highExterior H (awayD H stationH),
      middle.signExterior H (ne_of_lt signLo),middle.cleanExterior H (ne_of_lt Hmirror),cleanEq]
  refine ⟨?_,?_⟩
  · intro l
    have atStage : texEpochLaneGuideRead G hg (Q.staged.tapeB H) l.castSucc=
        texEpochLaneGuideRead G hg (Q.cleared.tapeB H) l.castSucc := by
      by_cases h : l=lane
      · subst l
        exact stageOffTrail H (ne_of_gt (trailCap.trans_lt stationH))
      · exact (tail.stageGuides H).2 _ (fun e=>by
        have v:=congrArg (fun i : Fin (k+1)=>i.val) e
        change l.val=lane.val at v
        exact h (Fin.ext v))
    rw [finalEcho,atStage,beforeH]
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [front.rGuide]
  · intro z h
    have zStation : Dp+Int.ofNat (4*L)<z := (stationH.trans Hmirror).trans h
    have offTrail : z≠trailing := ne_of_gt (trailCap.trans_lt zStation)
    have offW (i : Nat) (hi : i≤6*m) : z≠W+Int.ofNat i :=
      ne_of_gt (((Int.add_le_add_left (Int.ofNat_le.mpr hi) W).trans_lt Hmirror).trans h)
    have offShort (i : Nat) (hi : i<m) : z≠B0+Int.ofNat i := by
      apply ne_of_gt
      have cap : i≤m-1 := by omega
      rw [←shortHigh] at h
      exact (Int.add_le_add_left (Int.ofNat_le.mpr cap) B0).trans_lt h
    rw [finalEcho,tail.stageExterior z offTrail offW,tail.clearExterior z (awayD z zStation),seedB,
      middle.highExterior z (awayD z zStation),middle.signExterior z (ne_of_gt (signHi.trans h)),
      middle.cleanExterior z (ne_of_gt h),cleanEq,front.rBExterior z offShort]

end TwoTapes.Physical.Preparation
