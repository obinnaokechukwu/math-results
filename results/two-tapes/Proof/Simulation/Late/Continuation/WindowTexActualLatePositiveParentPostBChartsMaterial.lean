module
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexActualSelectedCodeThreeBranchChartsMaterial
public import WindowTexCounterActualArbitrarySlotDecision
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every parent physical B chart needed at actual late code3 return
is already read below the true child's Bc boundary. The measured
pre writes no earlier parent byte, and the strict child and two
caller rows preserve its exterior. The sole Bc-1 opcode cell has
its separately authored guide-preserving fact. This transfers all
earlier physical charts to the actual R2, not a future endpoint. -/
theorem texActualLatePositiveParentPostBChartsMaterial {Q a p b r k g raw:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g)
    (S:Table Q a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (station childFinish:Configuration Q a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (prePaid:Nat)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool)
    (guide:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool) (homeB:Fin raw→Bool)
    (Bp Bc B0 ALo maxB:Int) (m s L u j:Nat) (mp:0<m) (up:0<u)
    (align:B0+Int.ofNat (m-1)=Bc-2) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2)
    (separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo)
    (maxBound:maxB≤Bc-2) (center:Fin k→Nat)
    (preEarlier:∀ z,z<Bc-1 → (run S station prePaid).tapeB z=station.tapeB z)
    (childEarlier:∀ z,z<Bc → (run S childFinish 2).tapeB z=(run S station prePaid).tapeB z)
    (rightGuideKept:guide ((run S station prePaid).tapeB (Bc-1))=guide (station.tapeB (Bc-1))) :
    let gr:=texEpochRecordGuidePos hg
    let before:=run S childFinish 2
    (∀ i<m,let w:=station.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m)) →
    (∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (station.tapeB z)))))=decide (z=Bp)) →
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i))))=decide (i+1=s)) →
    (∀ l i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat s+Int.ofNat i))) l).2=decide (i=center l)) →
    (∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i)))))))=decide (i=0)) →
    (∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → guide (station.tapeB z)=decide (z=Bc-1)) →
    (∀ i<u,let w:=station.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (station.tapeB (ALo+Int.ofNat i)))=j →
    (∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (station.tapeB z))=decide (z=Bp)) →
    (∀ i<m,let w:=before.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m)) ∧
    (∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (before.tapeB z)))))=decide (z=Bp)) ∧
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld gr (before.tapeB (Bp+Int.ofNat i))))=decide (i+1=s)) ∧
    (∀ l i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (before.tapeB (Bp+Int.ofNat s+Int.ofNat i))) l).2=decide (i=center l)) ∧
    (∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (before.tapeB (Bp+Int.ofNat i)))))))=decide (i=0)) ∧
    (∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → guide (before.tapeB z)=decide (z=Bc-1)) ∧
    (∀ i<u,let w:=before.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (before.tapeB (ALo+Int.ofNat i)))=j ∧
    ∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (before.tapeB z))=decide (z=Bp) := by
  intro gr before short home header marked writerHome right ruler digits homeRaw
  have held (z:Int)(hz:z<Bc-1):before.tapeB z=station.tapeB z :=
    (childEarlier z (by omega)).trans (preEarlier z hz)
  have arithLo:ALo≤Bc-2:=by
    have nonneg:0≤Int.ofNat (u-1):=Int.natCast_nonneg _
    omega
  have shortBound (i:Nat)(hi:i<m):B0+Int.ofNat i<Bc-1:=by
    have le:Int.ofNat i≤Int.ofNat (m-1):=Int.ofNat_le.mpr (by omega)
    omega
  have arithBound (i:Nat)(hi:i<u):ALo+Int.ofNat i<Bc-1:=by
    have le:Int.ofNat i≤Int.ofNat (u-1):=Int.ofNat_le.mpr (by omega)
    omega
  have parentBound (i:Nat)(hi:i≤s+4*L):Bp+Int.ofNat i<Bc-1:=by
    have le:Int.ofNat i≤Int.ofNat (s+4*L):=Int.ofNat_le.mpr hi
    have cast:Int.ofNat (s+4*L)=Int.ofNat s+Int.ofNat (4*L):=(Int.ofNat_add_ofNat _ _).symm
    rw [cast] at le
    omega
  have laneBound (i:Nat)(hi:i≤4*L):Bp+Int.ofNat s+Int.ofNat i<Bc-1:=by
    have le:Int.ofNat i≤Int.ofNat (4*L):=Int.ofNat_le.mpr hi
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    dsimp only
    rw [held _ (shortBound i hi)]
    exact short i hi
  · intro z lo hi
    rw [held z (by omega)]
    exact home z lo hi
  · intro i hi
    rw [held _ (parentBound i (by omega))]
    exact header i hi
  · intro l i hi
    rw [held _ (laneBound i hi)]
    exact marked l i hi
  · intro i hi
    rw [held _ (parentBound i hi)]
    exact writerHome i hi
  · intro z lo hi
    by_cases atRight:z=Bc-1
    · subst z
      rw [childEarlier (Bc-1) (by omega),rightGuideKept]
      exact right _ lo hi
    · rw [held z (by omega)]
      exact right z lo hi
  · intro i hi
    dsimp only
    rw [held _ (arithBound i hi)]
    exact ruler i hi
  · have eq:∀ i<u,F.digit (before.tapeB (ALo+Int.ofNat i))=F.digit (station.tapeB (ALo+Int.ofNat i)):=by
      intro i hi
      rw [held _ (arithBound i hi)]
    exact (texSlotCounterValueCongr u _ _ eq).trans digits
  · intro z lo hi
    rw [held z (by omega)]
    exact homeRaw z lo hi

end TwoTapes.Physical.Preparation
