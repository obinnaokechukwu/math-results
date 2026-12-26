module
public import WindowTexWindowActualDisplacementTemplate
public import WindowTexActualDetectorSelectedShortObserverFactors
public import WindowTexActualDetectorRepaintCustodyCore

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected A template lens. The physical m-cap is the
actual second-short high freshly rebuilt by the measured range6
bank, not the old temporary staging record-end. The selected
logical glyph and other lanes are preserved by the actual
incoming tuple setter; protected fields include real nav/short
and old endpoint. -/
def texActualFirstChildTemplateLensMaterial {a p k g : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) :
    TexWindowDisplacementTemplateLens (2*TexSelectedAllocatorFullA p a)
      (2*TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) where
  pref := fun w=>(texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane).2
  cap := fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  keep := fun w=>(texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp w).1
  put := fun w f=>texEpochIncomingSlotPut (h:=TexActualDetectorDeepRawA a) hp E lane w ((texEpochIncomingSlotDatum hp E w lane).1,f)
  exact := by
    intro w f
    let value : Fin g×Bool:=((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane).1,f)
    let y:=texEpochIncomingSlotPut (h:=TexActualDetectorDeepRawA a) hp E lane w value
    have fields:=texEpochIncomingSlotPutFields (h:=TexActualDetectorDeepRawA a) hp E lane w value
    change (texEpochIncomingSlotDatum hp E y lane).2=f ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA y)=rulerHighBit (texActualDetectorFixedShortRead hp ha hA w) ∧
      (texEpochIncomingSlotProtected hp y).1=(texEpochIncomingSlotProtected hp w).1
    exact ⟨congrArg Prod.snd ((fields.2 lane).trans (ite_eq_left rfl)),
      (texActualDetectorFixedShortLowHighFactors hp ha hA).2 y w fields.1,congrArg Prod.fst fields.1⟩

/-- Every actual row of the selected template author retains
the complete protected A observer, and each other lane word
and the selected glyph. These facts concern the same measured
physical table and do not alter its actual stopping mark. -/
theorem texActualFirstChildTemplateLensRowsMaterial {a p k g b : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (marked : Fin b→Bool) (reverse : Bool) :
    let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
    let T:=texWindowDisplacementTemplateRows F marked reverse
    TexRepaintRowCustody (texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp) T ∧
    (∀ j≠lane,TexRepaintRowCustody (fun w=>texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w j) T) ∧
    TexRepaintRowCustody (fun w=>(texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane).1) T := by
  intro F T
  refine ⟨?_,?_,?_⟩
  · intro q x w
    unfold T texWindowDisplacementTemplateRows
    split
    · exact ⟨rfl,rfl⟩
    · exact ⟨(texEpochIncomingSlotPutFields (h:=TexActualDetectorDeepRawA a) hp E lane x _).1,rfl⟩
  · intro j ne q x w
    unfold T texWindowDisplacementTemplateRows
    split
    · exact ⟨rfl,rfl⟩
    · exact ⟨((texEpochIncomingSlotPutFields (h:=TexActualDetectorDeepRawA a) hp E lane x _).2 j).trans (ite_eq_right ne),rfl⟩
  · intro q x w
    unfold T texWindowDisplacementTemplateRows
    split
    · exact ⟨rfl,rfl⟩
    · have selected:= (texEpochIncomingSlotPutFields (h:=TexActualDetectorDeepRawA a) hp E lane x
          ((texEpochIncomingSlotDatum hp E x lane).1,decide (q=0) && !marked w)).2 lane
      rw [ite_eq_left rfl] at selected
      have glyph := congrArg (fun v : Fin g×Bool=>v.1) selected
      exact ⟨glyph,rfl⟩

end TwoTapes.Physical.Preparation
