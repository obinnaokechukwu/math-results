module
public import WindowTexActualFirstReturnParentChartsMaterial
public import WindowTexActualSelectedFirstOrderReachMirrorMaterial
public import WindowTexActualSuccessShiftMirrorRawControlMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal current selected B second short ruler under the
outer guide and tagged record planes. -/
def texActualFirstReflectShortBReadMaterial {p b r : Nat}
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) : Fin 4 :=
  unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w))

/-- The native mirror raw-control last component is the real
old ruler/body; the short selected reader factors through
that literal component, no alternate cardinality decoder. -/
theorem texActualFirstReflectShortBFactorsMaterial {p b r : Nat}
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y : Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (held : @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y)) :
    texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr x=
      texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr y := by
  let wx:=@stationarySlotOld (TexEpochRecordGuideSize r) (TexFixedArithFullB p b) (texEpochRecordGuidePos hg) x
  let wy:=@stationarySlotOld (TexEpochRecordGuideSize r) (TexFixedArithFullB p b) (texEpochRecordGuidePos hg) y
  have rawGuide:=congrArg (fun t=>t.2.2.2.2) held
  have raw : texPreparedChildRawB hB hp hd hr wx=texPreparedChildRawB hB hp hd hr wy :=
    congrArg (unitRulerOld hB) rawGuide
  have second : texFixedSecondBRead hb hp hB hd hr wx=texFixedSecondBRead hb hp hB hd hr wy := by
    unfold texFixedSecondBRead
    rw [raw]
  exact congrArg unitRulerBits second

/-- Parent original short B chart from the same actual reset,
cue79, order13 and read-only mirror approach. The actual
tuple-write interval is within 0..4L and the short ruler
band begins strictly beyond that station. The cue's outer
mirror author cannot change the raw short ruler; both later
banks echo B. Thus the true high-to-low chart is transported
without assuming a fresh B ruler or relying on final pose. -/
theorem texActualFirstReflectShortBChartMaterial {p b r k : Nat}
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (Dp B0 Bc : Int) (L m : Nat) (mp : 0<m) (fit : m≤L)
    (layout : Bc=Dp+Int.ofNat (4*L+1+(k+2)*m)) (pose : Bc=B0+Int.ofNat (m+1))
    (reset cue order mirror : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (resetChart : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (reset (B0+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (cueRaw : ∀ z,(∀ j<2*(2*m)+1,z≠Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat j)→
      stationarySlotOld (texEpochRecordGuidePos hg) (cue z)=stationarySlotOld (texEpochRecordGuidePos hg) (reset z))
    (orderEcho : order=cue) (mirrorEcho : mirror=order) :
    Bc-2=B0+Int.ofNat (m-1) ∧
    ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (mirror (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m) := by
  have mul : 2*m≤(k+2)*m := Nat.mul_le_mul_right m (by omega)
  have gap : Dp+Int.ofNat (4*L+1)≤B0 := by
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at layout pose ⊢
    omega
  have high : Bc-2=B0+Int.ofNat (m-1) := by
    rw [pose]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_sub (by omega : 1≤m)]
    omega
  refine ⟨high,?_⟩
  intro i hi
  have idx : m-1-i<m := by omega
  let z:=B0+Int.ofNat (m-1-i)
  have outside (j : Nat) (hj : j<2*(2*m)+1) :
      z≠Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat j := by
    change B0+Int.ofNat (m-1-i)≠_
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at gap
    simp only [Int.ofNat_eq_natCast]
    omega
  have unchanged : texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (mirror z)=
      texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (reset z) := by
    rw [mirrorEcho,orderEcho]
    unfold texActualFirstReflectShortBReadMaterial
    rw [cueRaw z outside]
  change rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (mirror z))=decide (i=0) ∧
    rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (mirror z))=decide (i+1=m)
  rw [unchanged]
  exact ⟨(resetChart _ idx).2.trans (decide_eq_decide.mpr (by omega)),
    (resetChart _ idx).1.trans (decide_eq_decide.mpr (by omega))⟩

end TwoTapes.Physical.Preparation
