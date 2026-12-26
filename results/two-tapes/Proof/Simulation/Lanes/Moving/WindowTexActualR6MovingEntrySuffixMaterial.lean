module
public import WindowTexActualR6MovingFitShiftModeMaterial
public import WindowTexOriginalActualMovingFullEntryTable
public import WindowTexActualR6MovingPrefixStaticMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original fixed range17 routes its literal positive 19
and zero 25 producing terminals to the common Prepared/Zero modes.
The physical symbol writes and motions of the selected 26 rows
are untouched. This installs a fixed table; not an execution claim. -/
def texActualR6MovingEntryOutputMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial)
    (i:Fin 26):Fin (q+texActualR6CoreExtraMaterial W):=
  if i=texOriginalActualMovingPositiveEntryStop then texActualR6PreparedModeMaterial q W
  else if i=texOriginalActualMovingZeroEntryStop then texActualR6ZeroModeMaterial q W
  else texActualR6CoreModeMaterial q W 17 (Fin.cast (by rfl) i)

def texActualR6MovingEntrySuffixMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (entry:Table 26 a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :=
  texActualR6RangeSuffixRowsMaterial W 17 (by rfl) entry (texActualR6MovingEntryOutputMaterial q W) rest

theorem texActualR6MovingEntrySuffixExactRowMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (entry:Table 26 a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i:Fin 26) (x:Fin a) (y:Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 17 (Fin.cast (by rfl) i)
    let row:=entry i x y
    texActualR6MovingEntrySuffixMaterial W entry rest z x y=
      ⟨texActualR6MovingEntryOutputMaterial q W row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  exact texActualR6RangeSuffixExactRowMaterial W 17 (by rfl) entry (texActualR6MovingEntryOutputMaterial q W) rest i x y

theorem texActualR6MovingEntrySuffixOutsideMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (entry:Table 26 a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z:Fin (texActualR6CoreExtraMaterial W))
    (outside:z.val<texActualR6CoreOffsetMaterial W 17∨texActualR6CoreOffsetMaterial W 17+26≤z.val)
    (x:Fin a) (y:Fin b) :
    texActualR6MovingEntrySuffixMaterial W entry rest z x y=rest z x y := by
  exact texActualR6RangeSuffixOutsideMaterial W 17 (by rfl) entry (texActualR6MovingEntryOutputMaterial q W) rest z outside x y

theorem texActualR6MovingEntryOutputTerminalsMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) :
    texActualR6MovingEntryOutputMaterial q W texOriginalActualMovingPositiveEntryStop=texActualR6PreparedModeMaterial q W ∧
    texActualR6MovingEntryOutputMaterial q W texOriginalActualMovingZeroEntryStop=texActualR6ZeroModeMaterial q W := by
  have different:texOriginalActualMovingZeroEntryStop≠texOriginalActualMovingPositiveEntryStop:=by decide
  unfold texActualR6MovingEntryOutputMaterial
  exact ⟨ite_eq_left rfl,(ite_eq_right different).trans (ite_eq_left rfl)⟩

def texActualR6ConcreteMovingEntryTableMaterial {p a b k g r : Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g) :
    Table 26 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let guide:=fun w=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  texOriginalActualMovingFullEntryTable hp hd hh hr hg D E guide slotLow

end TwoTapes.Physical.Preparation
