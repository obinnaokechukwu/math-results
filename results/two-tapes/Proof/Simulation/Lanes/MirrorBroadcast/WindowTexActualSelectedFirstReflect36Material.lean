module
public import WindowTexActualSelectedFirstReflectCapMaterial
public import WindowTexActualSelectedSlotOneRepositionMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original literal left-associated Reflect36 bank on
the current selected actual physical carrier: mirror2 paired
rewind2 inclusive cap28 and whole-slot advance4. -/
def texActualSelectedFirstReflect36TableMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g) :
    Table 36 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let front:=texActualSelectedFirstReflectCapTableMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let advance:=texActualAdvanceFirstSlotTableMaterial (b:=TexEpochRecordGuideSize r*TexFixedArithFullB p b) high
  phaseSpliceTable front advance (31:Fin 32) (0:Fin 4)

/-- Complete actual Reflect36 from the actual reflected
mirror approach, true rebuilt A short and actual selected
navigation chart. Price20m+width+3; exact new slot2 pose
and inclusive slot1 cap, the true reflected B data and all
other original words are preserved as precisely stated. -/
theorem texActualSelectedFirstReflect36MeasuredMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (B0 : Int) (m used width : Nat) (mp : 0<m) (fit : used≤m) (room : 6*m<width) (entry : c.state=0)
    (atHigh : c.headB=B0+Int.ofNat (m-1))
    (template : ∀ i<m,let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
      let w:=c.tapeA (c.headA+Int.ofNat i)
      F.pref w=decide (i<used) ∧ F.cap w=decide (i+1=m))
    (shortLow : ∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA (c.tapeA (c.headA+Int.ofNat i)))=decide (i=0))
    (origin : ∀ i≤6*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (mirrorChart : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (c.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (wholeHigh : ∀ i<width,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (c.tapeA (c.headA+Int.ofNat i))))=decide (i+1=width))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i≤width,ownsA (c.headA+Int.ofNat i))
    (grantA : ∀ i≤6*m,writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i) ∧ writesB (B0+Int.ofNat i)) :
    let T:=texActualSelectedFirstReflect36TableMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
    let seed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 28 (phaseSpliceOldCfg 2 c))
    let paid:=20*m+width+3
    let y:=run T seed paid
    let field:=fun w j=>@texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    TexEpochMeasuredBankCut T seed paid 35 ownsA ownsB ∧
    y.headA=c.headA+Int.ofNat width ∧ y.headB=c.headB ∧
    (∀ i<m,let w:=y.tapeB (B0+Int.ofNat (m-1-i))
      field w lane=(filler,decide (i<used)) ∧
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i+1=m)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,(∀ i≤6*m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    (∀ z,@texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ j≠lane,∀ z,field (y.tapeB z) j=field (c.tapeB z) j) ∧
    (∀ z,(∀ i<m,z≠B0+Int.ofNat i)→y.tapeB z=c.tapeB z) := by
  intro T seed paid y field
  let front:=texActualSelectedFirstReflectCapTableMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let advance:=texActualAdvanceFirstSlotTableMaterial (b:=TexEpochRecordGuideSize r*TexFixedArithFullB p b) high
  let frontSeed:=phaseSpliceOldCfg 28 (phaseSpliceOldCfg 2 c)
  let frontPaid:=m+m+(18*m+2)
  let mid:=run front frontSeed frontPaid
  let next:=phaseSpliceView (0:Fin 2) mid
  obtain ⟨first,atA,atB,ink,caps,rawA,outsideA,rawB,guide,other,outsideB⟩:=
    texActualSelectedFirstReflectCapMeasuredMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler c B0 m used mp fit entry atHigh
      template shortLow origin mirrorChart ownsA ownsB writesA writesB (fun i hi=>leaseA i (hi.trans room.le)) grantA leaseB
  have nextA : next.headA=c.headA := atA
  have nextB : next.headB=c.headB := atB
  have rawHeld (z : Int) : stationarySlotOld (by decide : 0<2) (next.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z) := rawA z
  have chart (i : Nat) (hi : i<width) : high (next.tapeA (next.headA+Int.ofNat i))=decide (i+1=width) := by
    rw [nextA]
    unfold high texActualMovingStageNavReadMaterial
    rw [rawHeld]
    exact wholeHigh i hi
  have currentLease (i : Nat) (hi : i≤width) : ownsA (next.headA+Int.ofNat i) := by
    rw [nextA]
    exact leaseA i hi
  have park : ownsB next.headB := by
    rw [nextB,atHigh]
    exact (leaseB (m-1) (by omega)).1
  have measured:=texActualAdvanceFirstSlotMeasuredMaterial high next width (by omega) rfl chart ownsA ownsB currentLease park
  have seedEq : phaseSpliceOldCfg 2 next=phaseSpliceView (0:Fin 4) mid := rfl
  have second : TexEpochMeasuredBankCut advance (phaseSpliceView (0:Fin 4) mid) (width+1) 3 ownsA ownsB := by
    rw [←seedEq]
    exact ⟨measured.1,congrArg Configuration.state measured.2.1,measured.2.2⟩
  obtain ⟨whole,finish⟩:=texEpochMeasuredBankAppend front advance frontSeed frontPaid (width+1) 31 0 3
    ownsA ownsB first second (Nat.succ_pos _)
  have bill : paid=frontPaid+(width+1) := by
    change 20*m+width+3=m+m+(18*m+2)+(width+1)
    omega
  have endEq : y=⟨35,mid.tapeA,mid.tapeB,c.headA+Int.ofNat width,c.headB⟩ := by
    change run (phaseSpliceTable front advance (31:Fin 32) (0:Fin 4)) (phaseSpliceOldCfg 4 frontSeed) paid=_
    rw [bill,finish,←seedEq,measured.2.1,nextA,nextB]
    rfl
  have stop : phaseSpliceNewMode 32 (3:Fin 4)=(35:Fin 36) := by decide
  rw [stop] at whole
  refine ⟨?_,congrArg Configuration.headA endEq,congrArg Configuration.headB endEq,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [bill]
    exact whole
  · intro i hi
    rw [endEq]
    exact ink i hi
  · intro i hi
    rw [endEq]
    exact caps i hi
  · intro z
    rw [endEq]
    exact rawA z
  · intro z away
    rw [endEq]
    exact outsideA z away
  · intro z
    rw [endEq]
    exact rawB z
  · intro z
    rw [endEq]
    exact guide z
  · intro j hj z
    rw [endEq]
    exact other j hj z
  · intro z away
    rw [endEq]
    exact outsideB z away

end TwoTapes.Physical.Preparation
