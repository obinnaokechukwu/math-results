module
public import WindowTexOriginalActualSuccessfulShiftLaneTable
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualAllSuccessfulShiftCount (k : Nat) : Nat := 73*(k-1+1)

def texOriginalActualAllSuccessfulShiftStop (k : Nat) : Fin (texOriginalActualAllSuccessfulShiftCount k) :=
  phaseSpliceNewMode (73*(k-1)) texOriginalActualSuccessfulShiftLaneStop

/-- Once-fixed selected shift sequence; no sibling ordinal or
runtime child count contributes a finite state. -/
def texOriginalActualAllSuccessfulShiftTable {p a b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool) :
    Table (texOriginalActualAllSuccessfulShiftCount k) (TexActualSuccessShiftA p a)
    (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  texActualFixedLanePrefixTableMaterial
    (fun lane : Fin k=>texOriginalActualSuccessfulShiftLaneTable hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB)
    texOriginalActualSuccessfulShiftLaneStop texOriginalActualSuccessfulShiftLaneStop 0 (k-1) (by omega)

end TwoTapes.Physical.Preparation
