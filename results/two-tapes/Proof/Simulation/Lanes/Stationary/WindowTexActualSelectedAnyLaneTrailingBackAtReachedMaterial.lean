module
public import WindowTexActualEnlargedTrailing28AtReachedAExteriorMaterial
public import WindowTexActualEnlargedInitialBack8Material
public import WindowTexActualEnlargedTrailing28AtReachedOtherACustodyMaterial
public import WindowTexActualSelectedTrailingAndInitialWindowAExteriorMaterial
public import WindowTexActualEnlargedTrailing28AtReachedMaterial
public import WindowTexActualSelectedTrailingAndInitialWindowOtherACustodyMaterial
public import WindowTexActualEnlargedTrailing28GrantsMaterial
public import WindowTexActualSelectedTrailingAndInitialWindowGuideCustodyMaterial
public import WindowTexActualDetectorSelectedShortObserverFactors
public import WindowTexActualSelectedInitialWindowStageMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected trailing28 from reached clear6 A1,Dp.
Inherited first short, inclusive cap and genuine origin read
through actual protected A fields; physical clear of the selected
guide and real D-high chart are independent. True signed source
geometry chooses its actual trailing/leading coordinates, not
an elective future configuration. The strengthened old measured
run retains actual guide and whole B exterior. -/
theorem texActualSelectedAnyLaneTrailingBackAtReachedMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (entry : c.state=0)
    (A1 Dp : Int) (K N m L q used : Nat) (Kroom : 8≤K) (mp : 0<m)
    (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m) (fit : used≤m)
    (atA : c.headA=A1) (atB : c.headB=Dp)
    (markChart : ∀ i≤q,texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (c.tapeB (Dp+Int.ofNat i))=decide (i=q))
    (clearChart : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (Dp+Int.ofNat i)) lane.castSucc=false)
    (rightChart : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (prior : Int→Fin (TexActualSuccessShiftA p a))
    (held : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (c.tapeA z)=
      texEpochIncomingSlotProtected hp (prior z))
    (short : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (prior (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (prior (A1+Int.ofNat i))=decide (i=6*m))
    (origin : ∀ i≤6*m,texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (prior (A1+Int.ofNat i))=decide (i=0))
    (priorB : Int→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (dLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (priorB (Dp+Int.ofNat i))=decide (i=0))
    (wLeft : ∀ i<6*m,texEpochRecordLeftRead hg (priorB (Dp+Int.ofNat (4*L+1+i)))=decide (i=0))
    (leftHeld : ∀ z,texEpochRecordLeftRead hg (c.tapeB z)=texEpochRecordLeftRead hg (priorB z))
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i) ∧ writesA (A1+Int.ofNat i))
    (parentB : ∀ z,Dp≤z→z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z) :
    let trailing:=signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) (3*m)
    let W:=c.headB+Int.ofNat (4*L+1)
    ∃ j≤4*L,texWindowTemplateBAddress reverse trailing (6*m)=c.headB+Int.ofNat j ∧
    let T:=texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse
    let seed:=phaseSpliceOldCfg 12 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 12 c))
    let paid:=(q+1)+6*m+1+(4*(6*m+1)+(4*L-j+2))
    let y:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 27 ownsA ownsB ∧ paid≤26*L ∧
    y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ i≤4*L,texEpochLaneGuideRead D hg (y.tapeB (c.headB+Int.ofNat i)) lane.castSucc=
      decide (c.headB+Int.ofNat i=trailing)) ∧
    (∀ i≤6*m,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (W+Int.ofNat i))) lane=
      texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (texWindowTemplateBAddress reverse trailing i))) lane) ∧
    (∀ l≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) l) ∧
    (∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (c.headB+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead D hg (y.tapeB z) l=
        texEpochLaneGuideRead D hg (c.tapeB z) l) ∧
    (∀ z,z≠trailing → (∀ i≤6*m,z≠W+Int.ofNat i) → y.tapeB z=c.tapeB z) ∧
    (∀ l≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) l=texEpochIncomingSlotDatum hp E (c.tapeA z) l) ∧
    (∀ z,(∀ i≤6*m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) hg
    let backSeed:=phaseSpliceView (0:Fin 8) y
    let backPaid:=6*m+4*L+3
    let out:=run back backSeed backPaid
    ReadOnlyBankRun back backSeed backPaid 7 A1 Dp ownsA ownsB ∧ backPaid≤9*L ∧
    out=⟨7,y.tapeA,y.tapeB,A1,Dp⟩ := by
  intro trailing W
  obtain ⟨j,jCap,jPose,cut,clock,aPose,bPose,flag,window,otherB,raw,protectedFields,guides,exterior,otherA,exteriorA⟩:=
    texActualEnlargedTrailing28AtReachedAExteriorMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse c entry
      A1 Dp K N m L q used Kroom mp layout lower upper fit atA atB markChart clearChart rightChart prior held short cap origin
      ownsA ownsB writesA writesB parentA parentB
  refine ⟨j,jCap,jPose,cut,clock,aPose,bPose,flag,window,otherB,raw,protectedFields,guides,exterior,otherA,exteriorA,?_⟩
  let T:=texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse
  let seed:=phaseSpliceOldCfg 12 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 12 c))
  let paid:=(q+1)+6*m+1+(4*(6*m+1)+(4*L-j+2))
  let y:=run T seed paid
  let v:=phaseSpliceView (0:Fin 2) y
  have pose : v.headB=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) := by
    change y.headB=_
    rw [bPose]
    rw [atB]
  have leftNow (z : Int) : texEpochRecordLeftRead hg (v.tapeB z)=texEpochRecordLeftRead hg (priorB z) :=
    (guides z).1.trans (leftHeld z)
  have two : 2*m≤L := by rw [layout]; exact Nat.mul_le_mul_right m (by omega)
  have park : ownsA v.headA := by
    change ownsA y.headA
    rw [aPose,atA]
    have positive : 0<K*L := Nat.mul_pos (by omega) (by omega)
    exact (by simpa using (parentA 0 positive).1)
  have lease (i : Nat) (h : i≤4*L+1+6*m) : ownsB (Dp+Int.ofNat i) := by
    have lo : Dp≤Dp+Int.ofNat i := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have hi : Dp+Int.ofNat i≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) := by
      have cap : (i:Int)≤((4*L+1+6*m:Nat):Int) := Int.ofNat_le.mpr h
      simp only [Int.ofNat_eq_natCast,Int.natCast_add] at cap ⊢
      omega
    exact (parentB _ lo hi).1
  obtain ⟨backRun,clockBack⟩:=texActualEnlargedInitialBack8MeasuredMaterial hg v rfl Dp L m mp two pose priorB
    dLeft wLeft leftNow ownsA ownsB park lease
  have vA : v.headA=A1 := aPose.trans atA
  rw [vA] at backRun
  exact ⟨backRun,clockBack,backRun.2.1⟩

end TwoTapes.Physical.Preparation
