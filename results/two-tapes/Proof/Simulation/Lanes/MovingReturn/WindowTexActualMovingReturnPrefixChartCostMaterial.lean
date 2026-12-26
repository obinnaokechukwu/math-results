module
public import WindowTexOriginalActualMovingFixedReturnLaneTables
public import WindowTexActualMovingOrientedChildCaptureMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact paid cost of the physically selected signed return lane. -/
def texActualMovingReturnLaneCostMaterial (W : Int) (m h j : Nat) (sign : Bool) : Nat :=
  let S:=W+Int.ofNat (8*m+1+j)
  let cue:=W+Int.ofNat (if sign then h+2*m else h-2*m)
  let far:=texActualDetectorCaptureAddress sign cue (4*m)
  (m+m+(m+m)+(j+1)+1)+((S-cue).toNat+1+1+(4*m+1)+(4*m+1+((W+Int.ofNat (6*m)-far).toNat+1)))

theorem texActualMovingReturnLaneCostBoundMaterial (W : Int) (m h j : Nat) (sign : Bool)
    (within : 2*m≤h ∧ h≤4*m) :
    texActualMovingReturnLaneCostMaterial W m h j sign≤26*m+2*j+8 := by
  let S:=W+Int.ofNat (8*m+1+j)
  let cue:=W+Int.ofNat (if sign then h+2*m else h-2*m)
  let far:=texActualDetectorCaptureAddress sign cue (4*m)
  have idx : (if sign then h+2*m else h-2*m)≤6*m := by cases sign <;> simp <;> omega
  have cueLo : W≤cue := by dsimp [cue]; have nn : 0≤Int.ofNat (if sign then h+2*m else h-2*m) := Int.natCast_nonneg _; omega
  have cueHi : cue≤S := by
    dsimp [cue,S]
    have bound : (if sign then h+2*m else h-2*m)≤8*m+1+j := by omega
    exact Int.add_le_add_left (Int.ofNat_le.mpr bound) W
  obtain ⟨l,hl,pose,_⟩:=texActualMovingOrientedChildCoordinatesFromMarkMaterial W 0
    (texActualOrientedWindowColumnMaterial 0 m sign h) m h sign within rfl (4*m) le_rfl
  have farPose : far=W+Int.ofNat l:=pose
  have farLo : W≤far := by rw [farPose]; have nn : 0≤Int.ofNat l:=Int.natCast_nonneg _; omega
  have farHi : far≤W+Int.ofNat (6*m) := by rw [farPose]; exact Int.add_le_add_left (Int.ofNat_le.mpr hl) W
  have d : (S-cue).toNat≤8*m+1+j := Int.ofNat_le.mp
    (show Int.ofNat (S-cue).toNat≤Int.ofNat (8*m+1+j) by
      rw [show Int.ofNat (S-cue).toNat=S-cue from Int.toNat_of_nonneg (by omega)]
      dsimp [S]
      omega)
  have back : (W+Int.ofNat (6*m)-far).toNat≤6*m := Int.ofNat_le.mp
    (show Int.ofNat (W+Int.ofNat (6*m)-far).toNat≤Int.ofNat (6*m) by
      rw [show Int.ofNat (W+Int.ofNat (6*m)-far).toNat=W+Int.ofNat (6*m)-far from Int.toNat_of_nonneg (by omega)]
      omega)
  change (m+m+(m+m)+(j+1)+1)+((S-cue).toNat+1+1+(4*m+1)+(4*m+1+((W+Int.ofNat (6*m)-far).toNat+1)))≤_
  omega

/-- Causal returned moving chart. For each earlier lane, the
actual strict child trace has already replaced the full logical
signed W; its temporary selected guide is now false. Later lanes
still contain their actual entry data and actual authored cue.
All staged child data in A remain available for the next lane. -/
structure TexOriginalMovingReturnPrefix {p a b k r g q : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (launch : Fin q) (Aj W limit : Int) (m : Nat) (head : Fin k → Nat) (sign : Fin k → Bool)
    (center : Fin k → Int) (v out : TexActualVirtualRecordMaterial k g)
    (base : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (done : Nat)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) : Prop where
  mode : x.state=launch
  a : x.headA=Aj
  b : x.headB=W+Int.ofNat (6*m)
  tapeA : x.tapeA=base.tapeA
  leftB : ∀ z,texEpochRecordLeftRead hg (x.tapeB z)=texEpochRecordLeftRead hg (base.tapeB z)
  wallB : ∀ z,texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)
  outsideB : ∀ z,z<W ∨ W+Int.ofNat (6*m)<z → x.tapeB z=base.tapeB z
  cues : ∀ j : Fin k,∀ z,W≤z → z≤limit →
    texEpochLaneGuideRead D hg (x.tapeB z) j.castSucc=
      if j.val<done then false else decide (z=W+Int.ofNat (if sign j then head j+2*m else head j-2*m))
  words : ∀ j : Fin k,∀ i≤6*m,
    let current:=if j.val<done then out else v
    let z:=texActualOrientedWindowColumnMaterial (center j) m (sign j) i
    texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (W+Int.ofNat i))) j=
      (current.data j z,decide (z=current.head j))


end TwoTapes.Physical.Preparation
