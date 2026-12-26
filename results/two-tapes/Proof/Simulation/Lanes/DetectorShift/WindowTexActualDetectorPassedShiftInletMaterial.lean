module
public import WindowTexActualDetectorFitPrefixChart
public import WindowTexActualSuccessShiftCapPairMaterial
public import WindowTexOriginalSharedFrameCarrierMaterial
public import WindowUnarySignedRulerDrive
public import WindowTexActualSignedFitExitMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual completed all-lane detector preserves the exact
returned signed W record and its saved entry strip, and restores
every selected A prefix.  At the genuine passed terminal the
next local shift launch is the same tape/head image viewed at
its finite launch.  Every chart needed by the 73-mode local
shift is inherited from these actual physical fields; no
successful shift or future physical configuration is assumed.
This is an inlet chart theorem, not a claim of global mounting. -/
theorem texActualDetectorPassedShiftInletMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (lowFactor : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→slotLow x=slotLow y)
    (highFactor : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→shortHigh x=shortHigh y)
    (rightFactor : ∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y→parentRight x=parentRight y)
    (base tested : Configuration 90 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (Aj W Bc : Int) (m n : Nat) (used head : Fin k→Nat) (mp : 0<m) (np : 10≤n)
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (completed : TexActualDetectorFitPrefixChart (hRaw:=TexActualDetectorDeepRawA a) hp hd hh hr hg D E Aj W m used head base k tested)
    (passed : texOriginalActualFitPrefixFailed m used head k=false)
    (savedMark : ∀ j i,i<m→(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).2=decide (i<used j))
    (baseLow : ∀ i≤7*m,slotLow (base.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (baseHigh : ∀ i<m,shortHigh (base.tapeA (Aj+Int.ofNat i))=decide (i+1=m))
    (baseB : ∀ i<m,let y:=base.tapeB (signedRulerAddress (Bc-2) .left i); highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (baseZero : ∀ lane : Fin k,∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2 →texEpochLaneGuideRead D hg (base.tapeB z) lane.castSucc=false)
    (baseRight : ∀ z,W≤z→z≤Bc-1 →parentRight (base.tapeB z)=decide (z=Bc-1))
    (baseWall : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (baseLeft : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (base.tapeB z)=decide (z=W))
    (baseSavedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (center : Fin k→Int) (reverse : Fin k→Bool)
    (entry out : TexActualVirtualRecordMaterial k g)
    (oldChart : TexActualSignedWindowChartMaterial W m center reverse
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).1)
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).2) base out)
    (savedGlyph : ∀ j i,i<used j→
      (texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).1=
        entry.data j (texActualSignedWindowColumnMaterial center reverse m (6*m+1+i) j)) :
    let z:=phaseSpliceView (0:Fin 73) tested
    tested.state=texOriginalActualFitStickyLaunch false ∧
    z.state=0 ∧ z.headA=Aj ∧ z.headB=W+Int.ofNat (6*m) ∧
    (∀ j : Fin k,∀ i<m,let w:=z.tapeA (Aj+Int.ofNat i);
      (texEpochIncomingSlotDatum hp E w j).2=decide (i<used j) ∧ shortHigh w=decide (i+1=m)) ∧
    (∀ i≤7*m,slotLow (z.tapeA (Aj+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<m,let y:=z.tapeB (signedRulerAddress (Bc-2) .left i); highB y=decide (i=0) ∧ lowB y=decide (i+1=m)) ∧
    (∀ lane : Fin k,∀ v,W+Int.ofNat (6*m)<v→v≤Bc-2 →texEpochLaneGuideRead D hg (z.tapeB v) lane.castSucc=false) ∧
    (∀ v,W≤v→v≤Bc-1 →parentRight (z.tapeB v)=decide (v=Bc-1)) ∧
    (∀ v,W≤v→v≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (z.tapeB v) (Fin.last k)=decide (v=W+Int.ofNat (6*m))) ∧
    (∀ v,W≤v→v≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (z.tapeB v)=decide (v=W)) ∧
    (∀ i≤m+1,texEpochRecordLeftRead hg (z.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1)) ∧
    TexActualSignedWindowChartMaterial W m center reverse
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).1)
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).2) z out ∧
    (∀ j i,i<used j→
      (texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (z.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).1=
        entry.data j (texActualSignedWindowColumnMaterial center reverse m (6*m+1+i) j)) := by
  intro z
  have state : tested.state=texOriginalActualFitStickyLaunch false := by
    rw [completed.mode,passed]
  have raw (v : Int) : stationarySlotOld (texEpochRecordGuidePos hg) (z.tapeB v)=
      stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB v) := completed.rawB v
  have outside (v : Int) (away : v<W∨W+Int.ofNat (6*m)<v) :
      z.tapeB v=base.tapeB v := completed.outsideB v away
  refine ⟨state,rfl,completed.a,completed.b,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j i hi
    exact ⟨(congrArg Prod.snd (completed.restored j j.isLt i hi)).trans (savedMark j i hi),
      (highFactor _ _ (completed.keepA _)).trans (baseHigh i hi)⟩
  · intro i hi
    exact (lowFactor _ _ (completed.keepA _)).trans (baseLow i hi)
  · intro i hi
    dsimp only
    have away : W+Int.ofNat (6*m)<signedRulerAddress (Bc-2) .left i := by
      unfold signedRulerAddress
      simp only [Motion.delta,Int.neg_mul,Int.one_mul]
      rw [layout]
      have cap:12*m≤(n+2)*m:=Nat.mul_le_mul_right m (by omega)
      change W+((6*m:Nat):Int)<W+(((n+2)*m:Nat):Int)-2+ -(i:Int)
      omega
    rw [outside _ (Or.inr away)]
    exact baseB i hi
  · intro j v lo hi
    rw [outside v (Or.inr lo)]
    exact baseZero j v lo hi
  · intro v lo hi
    exact (rightFactor _ _ (raw v)).trans (baseRight v lo hi)
  · intro v lo hi
    exact (completed.wallB v).trans (baseWall v lo hi)
  · intro v lo hi
    exact (completed.leftB v).trans (baseLeft v lo hi)
  · intro i hi
    exact (completed.leftB _).trans (baseSavedLeft i hi)
  · intro i hi j
    have word := congrArg (fun w=>texActualDetectorRawBLaneWord hp hd hh hr E w j)
      (raw (W+Int.ofNat i))
    exact ⟨(congrArg Prod.fst word).trans (oldChart i hi j).1,
      (congrArg Prod.snd word).trans (oldChart i hi j).2⟩
  · intro j i hi
    exact (congrArg (fun w=>(texActualDetectorRawBLaneWord hp hd hh hr E w j).1)
      (raw (W+Int.ofNat (7*m+1)+Int.ofNat i))).trans (savedGlyph j i hi)

end TwoTapes.Physical.Preparation
