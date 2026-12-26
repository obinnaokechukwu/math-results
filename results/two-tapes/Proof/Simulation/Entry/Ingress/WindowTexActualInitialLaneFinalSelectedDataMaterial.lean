module
public import WindowTexActualInitialSignedStationaryGeometryMaterial
public import WindowTexActualSelectedTrailingAndInitialWindowAExteriorMaterial
public import WindowTexActualSelectedIncoming24MeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The current selected lane's genuine incoming distribution
and staged W record survive the actual later local writes.
The signed geometry places every source word in the actual
unchanged D interval; the final local stage writes only first-slot
A, so already assigned later A strips are not inferred from
protected fields alone. All reads are the original stationary
raw words at their actual signed physical addresses. -/
theorem texActualInitialLaneFinalSelectedDataMaterial {a p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (filler : Fin g) (reverse : Bool)
    (A1 Dp : Int) (K N m L q used : Nat) (Kroom : 8≤K) (mp : 0<m)
    (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m) (fit : used≤m)
    (incomingA clearA stageA finalA : Int→Fin (TexActualSuccessShiftA p a))
    (beforeB inletB clearB stageB finalB : Int→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let width:=K*m
    let start:=if N=0∨used=0 then Dp+Int.ofNat q
      else signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion reverse) (3*m+1)
    let trailing:=signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) (3*m)
    let W:=Dp+Int.ofNat (4*L+1)
    (∀ j<N,∀ i<m,texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
      (incomingA (A1+Int.ofNat width+Int.ofNat (j*width+i))) lane=
      if i<used then ((texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) (inletB (texWindowTemplateBAddress reverse start (j*used+i)))) lane).1,true)
      else (filler,false)) →
    clearA=incomingA →
    (∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i) → stageA z=clearA z) →
    finalA=stageA →
    (∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (inletB (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (Dp+Int.ofNat i))) →
    (∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (clearB (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (Dp+Int.ofNat i))) →
    (∀ i≤6*m,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (stageB (W+Int.ofNat i))) lane=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (clearB (texWindowTemplateBAddress reverse trailing i))) lane) →
    (∀ i≤4*L,texEpochLaneGuideRead G hg (stageB (Dp+Int.ofNat i)) lane.castSucc=decide (Dp+Int.ofNat i=trailing)) →
    finalB=stageB →
    (∀ j<N,∀ i<m,texEpochIncomingSlotDatum hp E (finalA (A1+Int.ofNat width+Int.ofNat (j*width+i))) lane=
      if i<used then ((texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (texWindowTemplateBAddress reverse start (j*used+i)))) lane).1,true)
      else (filler,false)) ∧
    (∀ i≤6*m,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (finalB (W+Int.ofNat i))) lane=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (texWindowTemplateBAddress reverse trailing i))) lane) ∧
    (∀ i≤4*L,texEpochLaneGuideRead G hg (finalB (Dp+Int.ofNat i)) lane.castSucc=decide (Dp+Int.ofNat i=trailing)) := by
  intro width start trailing W datum clearEcho stageExterior backA inletRaw clearRaw sourceW sourceFlag backB
  obtain ⟨_,_,incomingGeometry,_,trailingGeometry⟩:=texActualInitialSignedStationaryGeometryMaterial
    Dp (N+2) m L q used (by omega) mp layout lower upper fit reverse
  have address (z : Int) (lo : Dp≤z) (hi : z≤Dp+Int.ofNat (4*L)) : ∃ i≤4*L,z=Dp+Int.ofNat i := by
    let i:=(z-Dp).toNat
    have cast : (i:Int)=z-Dp := Int.toNat_of_nonneg (by omega)
    have iCap : i≤4*L := by
      apply Int.ofNat_le.mp
      change z≤Dp+((4*L:Nat):Int) at hi
      rw [cast]
      omega
    exact ⟨i,iCap,by change z=Dp+(i:Int); rw [cast]; omega⟩
  have widthRoom : 6*m<width := by
    have w : 8*m≤width := Nat.mul_le_mul_right m Kroom
    omega
  have inBounds (j i : Nat) (hj : j<N) (hi : i<used) : j*used+i≤N*used := by
    have t:=Nat.mul_le_mul_right used (show j+1≤N by omega)
    rw [Nat.succ_mul] at t
    omega
  refine ⟨?_,?_,?_⟩
  · intro j hj i hi
    let z:=A1+Int.ofNat width+Int.ofNat (j*width+i)
    have off (t : Nat) (ht : t≤6*m) : z≠A1+Int.ofNat t := by
      have lower : A1+Int.ofNat width≤z := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
      exact ne_of_gt ((Int.add_lt_add_left (Int.ofNat_lt.mpr (ht.trans_lt widthRoom)) A1).trans_le lower)
    change texEpochIncomingSlotDatum hp E (finalA z) lane=_
    rw [backA,stageExterior z off,clearEcho,datum j hj i hi]
    by_cases h : i<used
    · rw [ite_eq_left h,ite_eq_left h]
      have bound : j*used+i≤(N+2-2)*used := by simpa using inBounds j i hj h
      have geo := incomingGeometry (j*used+i) bound
      have actualGeo : Dp≤texWindowTemplateBAddress reverse start (j*used+i) ∧
        texWindowTemplateBAddress reverse start (j*used+i)≤Dp+Int.ofNat (4*L) := by simpa [start] using geo
      obtain ⟨t,ht,pose⟩:=address _ actualGeo.1 actualGeo.2
      rw [pose,inletRaw t ht]
    · rw [ite_eq_right h,ite_eq_right h]
  · intro i h
    rw [backB,sourceW i h]
    have geo := trailingGeometry i h
    obtain ⟨t,ht,pose⟩:=address (texWindowTemplateBAddress reverse trailing i) geo.1 geo.2
    rw [pose,clearRaw t ht]
  · intro i h
    rw [backB]
    exact sourceFlag i h

end TwoTapes.Physical.Preparation
