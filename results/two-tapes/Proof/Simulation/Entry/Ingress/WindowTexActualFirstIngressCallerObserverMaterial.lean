module
public import WindowTexActualR6FirstDirectIngressBankMaterial
public import WindowTexRefinedActualFullBpPut
public import WindowTexOriginalSharedFrameCarrierMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The literal caller cell on the actual full local run at the
actual stage, choice and selected branch cost. No extra tick. -/
def texActualFirstIngressCallerCellMaterial {k a b : Nat}
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (seed : Configuration (texActualR6FirstDirectStageModeCountMaterial k) a b)
    (stagePaid localPaid : Nat) (Bc : Int) : Fin b :=
  (run (texActualR6FirstDirectFixedIngressTableMaterial C)
    (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 seed)))
    (stagePaid+1+localPaid)).tapeB (Bc-1)

def TexActualFirstIngressCallerObserverMaterial {k a b : Nat} {α : Type}
    (read : Fin b→α) (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (seed : Configuration (texActualR6FirstDirectStageModeCountMaterial k) a b)
    (stagePaid localPaid : Nat) (Bc : Int) : Prop :=
  read (texActualFirstIngressCallerCellMaterial C seed stagePaid localPaid Bc)=
    read ((run C.stage seed stagePaid).tapeB (Bc-1))

/-- The genuine selected Bp reader factors through the old
header-body carrier. The caller code occupies a distinct outer
unit ruler, hence a body equality determines the same Bp tag. -/
theorem texActualSelectedBpReadOfHeaderBodyEqMaterial {b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (held : texHeaderBody hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) x))=
      texHeaderBody hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) y))) :
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr x=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr y :=by
  unfold texRefinedActualFullBpRead texFixedArithBRead texFixedSecondBRead texPreparedChildRawB
  rw [held]

end TwoTapes.Physical.Preparation
