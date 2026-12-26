module
public import WindowTexActualLaneGuideThreeReturnMaterial
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualLateMovingFullHeaderWriterMaterial
public import WindowTexActualDetectorSelectedShortObserverFactors
public import WindowTexActualVirtualExitRelationMaterial
public import WindowTexActualR6MovingEntrySuffixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual moving entry raw ABI: the physically reinstalled positive header
is outside the copied child columns. At exponent zero the actual copied record
preserves the independent raw header token and short A high. The caller code is
the actual separately authored code2 cell. All readback is from one same
measured entry, never from its terminal mode alone. -/
theorem texActualMovingEntryChildRawAbiMaterial {p a b k g r:Nat}
    (hp:0<p) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (logical:TexActualVirtualRecordMaterial k g)
    (Aj Bc:Int) (e:Nat)
    (inA outA:Int→Fin (TexActualSuccessShiftA p a))
    (picked outB:Int→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let m:=2^e
    let gr:=texEpochRecordGuidePos hg
    let H:=texActualLateMovingFullHeaderWriterMaterial hd hr gr
    (∀ i<e,let w:=picked (Bc+Int.ofNat i);H.token w=true∧H.first w=decide (i=0)∧H.last w=decide (i+1=e)) →
    (e=0→H.token (picked Bc)=false) →
    unitRulerBits (stationarySlotOld gr (picked (Bc-1)))=(2:Fin 4) →
    (∀ z,(∀ i≤4*m,z≠Bc+Int.ofNat e+Int.ofNat i) → outB z=picked z) →
    (∀ i≤4*m,let w:=stationarySlotOld gr (outB (Bc+Int.ofNat e+Int.ofNat i))
      let old:=stationarySlotOld gr (picked (Bc+Int.ofNat e+Int.ofNat i))
      unitRulerBits w=unitRulerBits old ∧ unitRulerBits (unitRulerOld hr w)=unitRulerBits (unitRulerOld hr old) ∧
      unitRulerBits (unitRulerOld hh (unitRulerOld hr w))=unitRulerBits (unitRulerOld hh (unitRulerOld hr old))) →
    (∀ i≤4*m,∀ j,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (outB (Bc+Int.ofNat e+Int.ofNat i))) j=
      texEpochIncomingSlotDatum hp E (inA (Aj+Int.ofNat i)) j) →
    (∀ j i,i≤4*m → texEpochIncomingSlotDatum hp E (inA (Aj+Int.ofNat i)) j=
      (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) →
    outA=inA →
    (∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (inA (Aj+Int.ofNat i));
      rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)) →
    (∀ i<e,let w:=outB (Bc+Int.ofNat i);let x:=unitRulerOld hr (stationarySlotOld gr w)
      texActualSharedUnitTokenMaterial hr gr w=true∧rulerLowBit (texHeaderFlags hd x)=decide (i=0)∧rulerHighBit (texHeaderFlags hd x)=decide (i+1=e)) ∧
    (e=0→texActualSharedUnitTokenMaterial hr gr (outB Bc)=false ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) (outA Aj))))=true) ∧
    texActualLaneGuideCallerCode gr (outB (Bc-1))=(2:Fin 4) ∧
    (∀ i<4*m+1,∀ j,texActualSelectedRecordColumnMaterial hp hd hr hg E (outB (Bc+Int.ofNat e+Int.ofNat i)) j=
      (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) :=by
  intro m gr H digits empty opcode exterior raw columns staged heldA short
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have off (j:Nat)(_hj:j≤4*m):Bc+Int.ofNat i≠Bc+Int.ofNat e+Int.ofNat j:=by
      change Bc+(i:Int)≠Bc+(e:Int)+(j:Int)
      omega
    rw [exterior _ off]
    exact digits i hi
  · intro ez
    have raw0:unitRulerBits (unitRulerOld hr (stationarySlotOld gr (outB Bc)))=
        unitRulerBits (unitRulerOld hr (stationarySlotOld gr (picked Bc))):=by
      have same:=(raw 0 (Nat.zero_le _)).2.1
      rw [ez] at same
      change unitRulerBits (unitRulerOld hr (stationarySlotOld gr (outB (Bc+(0:Int)+0))))=
        unitRulerBits (unitRulerOld hr (stationarySlotOld gr (picked (Bc+(0:Int)+0)))) at same
      simpa only [Int.add_zero] using same
    have token:texActualSharedUnitTokenMaterial hr gr (outB Bc)=false:=by
      unfold texActualSharedUnitTokenMaterial
      rw [raw0]
      exact empty ez
    have mOne:m=1:=by dsimp only [m]; rw [ez]; rfl
    have h:0<m:=by omega
    have digit:=(short 0 h).2
    have top:rulerHighBit (texActualDetectorFixedShortRead hp ha hA (inA Aj))=true:=by
      change rulerHighBit (texActualDetectorFixedShortRead hp ha hA (inA (Aj+(0:Int))))=decide (0+1=m) at digit
      rw [Int.add_zero,mOne] at digit
      exact digit
    refine ⟨token,?_⟩
    rw [heldA]
    exact top
  · have off (i:Nat)(_hi:i≤4*m):Bc-1≠Bc+Int.ofNat e+Int.ofNat i:=by
      have a:0≤Int.ofNat e:=Int.ofNat_le.mpr (Nat.zero_le _)
      have b:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    rw [exterior _ off]
    exact opcode
  · intro i hi j
    exact (columns i (by omega) j).trans (staged j i (by omega))

end TwoTapes.Physical.Preparation
