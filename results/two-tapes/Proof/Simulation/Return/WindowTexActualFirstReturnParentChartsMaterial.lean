module
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualFirstReturnBRecordReadsMaterial
public import WindowTexActualFirstReturnSelectedBShortReadsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact raw parent station observations used by the new chosen
cue-author tail. The logical mark and independently tagged end
remain distinct fields of the original raw word. -/
def texActualFirstReturnParentRawMarkMaterial {p b k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃(Fin k→Fin g×Bool)) (w : Fin (TexOriginalSharedFrameB p b)) (j : Fin k) : Bool :=
  (E (stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w)))) j).2

def texActualFirstReturnParentRawEndMaterial {p b : Nat}
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (w : Fin (TexOriginalSharedFrameB p b)) : Bool :=
  decide (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w)))=(1:Fin 2))

theorem texActualFirstReturnParentStationChartMaterial {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<h) (E : Fin p≃(Fin k→Fin g×Bool))
    (Bparent : Int) (s L : Nat)
    (out : Int→Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (logical : TexActualVirtualRecordMaterial k g)
    (columns : ∀ i<4*L+1,∀ j : Fin k,
        texActualSelectedRecordColumnMaterial hp hd hr hg E (out (Bparent+Int.ofNat s+Int.ofNat i)) j=
          (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L)))
    (ends : ∀ i≤4*L,texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (out (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then 1 else 0)) :
    (∀ i<4*L+1,texActualFirstReturnParentRawEndMaterial hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (out (Bparent+Int.ofNat s+Int.ofNat i)))=decide (i+1=4*L+1)) ∧
    (∀ i<4*L+1,∀ j,texActualFirstReturnParentRawMarkMaterial hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (out (Bparent+Int.ofNat s+Int.ofNat i))) j=decide (i=2*L)) := by
  refine ⟨?_,?_⟩
  · intro i hi
    have eq:=ends i (by omega)
    change decide (texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (out (Bparent+Int.ofNat s+Int.ofNat i))=1)=_
    rw [eq]
    by_cases last : i=4*L
    · have succEq : i+1=4*L+1 := by omega
      rw [ite_eq_left last]
      exact (by decide : decide ((1:Fin 2)=1)=true).trans (decide_eq_true succEq).symm
    · have succNe : i+1≠4*L+1 := by omega
      rw [ite_eq_right last]
      exact (by decide : decide ((0:Fin 2)=1)=false).trans (decide_eq_false succNe).symm
  · intro i hi j
    exact congrArg Prod.snd (columns i hi j)

/-- The already physically retained startup short ruler survives
the same actual chosen strict child and reset raw exterior.
No reverse inference from the final heads or deep observer. -/
theorem texActualFirstReturnParentShortChartMaterial {p b h : Nat}
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<h)
    (B0 Bc : Int) (m : Nat) (pose : Bc=B0+Int.ofNat (m+1))
    (reached out : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (chart : ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (reached (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (held : ∀ z,z<Bc-1 → stationarySlotOld (texEpochRecordGuidePos hg) (out z)=stationarySlotOld (texEpochRecordGuidePos hg) (reached z)) :
    ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (out (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m) := by
  intro i hi
  have below : B0+Int.ofNat i<Bc-1 := by
    rw [pose]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add]
    omega
  dsimp only
  rw [held _ below]
  exact chart i hi

end TwoTapes.Physical.Preparation
