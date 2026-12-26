module
public import WindowTexActualSelectedAllLanePhysicalTableMaterial
public import WindowTexActualR6AllLanePhysicalRestMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The concrete actual selected all-lane physical fallback for
the current enlarged fixed P. It uses the literal actual logical
Fin k controller and existing native selected physical carriers;
the wider physical area does not enlarge the logical lane count.
The final producing mode moves into actual range9 ready0. This
can serve as the rest under the first-lane proper-prefix overlays. -/
def texActualR6SelectedAllLanePhysicalRestMaterial {q p a b k g r : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hk : 0<k)
    (allWidth : W.epochAllLaneModes=k*(315+2*k)+10)
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→
      Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a)
        (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) :=
  let bank:=texActualSelectedAllLanePhysicalTableMaterial hk h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
  texActualR6AllLanePhysicalRestMaterial W (by omega) (by
    rw [texActualSelectedDistinctHighAllLanePrefixWidthMaterial k hk,allWidth]) bank rest

end TwoTapes.Physical.Preparation
