module
public import WindowTexActualLateCodeThreeSelectedBanksMaterial
public import WindowTexActualSuccessShiftMirrorRawControlMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal restored-mark and reflected-source read-only rows. -/
theorem texActualLateWriterSourceRowEchoMaterial {a b:Nat}
    (marked:Fin b→Bool) (shortLow shortHigh:Fin a→Bool) :
    ∀ q x y,(texActualRestoredMarkSourceTable marked shortLow shortHigh q x y).writeA=x ∧
      (texActualRestoredMarkSourceTable marked shortLow shortHigh q x y).writeB=y := by
  intro q x y
  unfold texActualRestoredMarkSourceTable
  split
  · split <;> exact ⟨rfl,rfl⟩
  · dsimp only
    unfold texStationarySourceLeftTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · split
      · split <;> exact ⟨rfl,rfl⟩
      · split
        · split <;> exact ⟨rfl,rfl⟩
        · split
          · split <;> exact ⟨rfl,rfl⟩
          · exact ⟨rfl,rfl⟩

/-- A shared retained writer genuinely changes the selected B datum,
but every row preserves the native raw control word (all saved
header/ruler/record end and deep tagged old body). A echoes. -/
theorem texActualLateWriterCopyRawRowMaterial {p b h k g:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E:Fin p≃TexOriginalLogicalRecord k g) (j:Fin k) :
    let T:=texOriginalSharedRetainedWriteTable (h:=h) hp hd hh hr E j .right
    let raw:=texEpochMirrorRawControl hp hd hh hr
    ∀ q x y,(T q x y).writeA=x ∧ raw (T q x y).writeB=raw y := by
  intro T raw q x y
  unfold T texOriginalSharedRetainedWriteTable
  split
  · dsimp only
    split <;> exact ⟨rfl,texEpochMirrorRawControlPutHeld hp hd hh hr y _⟩
  · exact ⟨rfl,rfl⟩

/-- Exact selected original serial writer on the full physical
carrier. All its literal rows (mark seek, true per-lane copy,
rewinds and parent header seeks) echo A and preserve the independent
B raw-control plus outer guide payload, even on legitimate writes
of returned lane data. -/
theorem texActualLateCodeThreeWriterRowCustodyMaterial {p a b r k g raw : Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool) :
    let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    let Bobs:=fun w:Fin (r*TexOriginalSharedFrameB p b)=>
      (stationarySlotPayload gr w,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr w))
    ∀ q x y,(C.writer q x y).writeA=x ∧ Bobs (C.writer q x y).writeB=Bobs y := by
  intro C Bobs
  let h:=2*(2*TexChildHeaderAlphabet (TexActualDetectorDeepRawA a))
  let A:=2*(p*h)
  let B:=TexOriginalSharedFrameB p b
  let old:=texEpochMirrorRawControl hp hd hh hr
  have inlet (home last : Fin B→Bool) : ∀ (q:Fin 3) (x:Fin A) y,
      (texDirectSuffixStationaryInletTable home last q x y).writeA=x ∧
      (texDirectSuffixStationaryInletTable home last q x y).writeB=y := by
    intro q x y
    unfold texDirectSuffixStationaryInletTable
    split
    · exact ⟨rfl,rfl⟩
    · split
      · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
  have cycle (j:Fin k) (marked : Fin B→Bool) (slo shi low : Fin A→Bool) (home last:Fin B→Bool) :
      ∀ q x y,(texActualDirectSuffixThreePredicateLaneCycleTable marked slo shi low
        (texOriginalSharedRetainedWriteTable (h:=h) hp hd hh hr E j .right) home last q x y).writeA=x ∧
      old (texActualDirectSuffixThreePredicateLaneCycleTable marked slo shi low
        (texOriginalSharedRetainedWriteTable (h:=h) hp hd hh hr E j .right) home last q x y).writeB=old y := by
    intro q x y
    unfold texActualDirectSuffixThreePredicateLaneCycleTable
    split
    · dsimp only
      have h:=texActualLateWriterSourceRowEchoMaterial marked slo shi (⟨q.val,by assumption⟩ : Fin 6) x y
      exact ⟨h.1,congrArg old h.2⟩
    · dsimp only
      split
      · exact texActualLateWriterCopyRawRowMaterial (h:=h) hp hd hh hr E j 0 x y
      · split
        · exact ⟨rfl,rfl⟩
        · split
          · dsimp only
            have h:=inlet home last (⟨q.val-8,by omega⟩ : Fin 3) x y
            exact ⟨h.1,congrArg old h.2⟩
          · exact ⟨rfl,rfl⟩
  have serial (lanes : Fin k→Table 11 A B)
      (safe : ∀ j q x y,(lanes j q x y).writeA=x ∧ old (lanes j q x y).writeB=old y) :
      ∀ q x y,(texOriginalFailedDirectSerialTable lanes q x y).writeA=x ∧
        old (texOriginalFailedDirectSerialTable lanes q x y).writeB=old y := by
    intro q x y
    unfold texOriginalFailedDirectSerialTable
    split
    · dsimp only
      exact safe _ _ x y
    · exact ⟨rfl,rfl⟩
  let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
  let lane:=fun j:Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
    (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
    (fun x=>rulerLowBit (texActualLateCodeThreeOldShortMaterial ha hA (stationaryTaggedSlotOld hp x)))
    (fun x=>rulerHighBit (texActualLateCodeThreeOldShortMaterial ha hA (stationaryTaggedSlotOld hp x)))
    (fun x=>rulerLowBit (unitRulerBits (texActualLateCodeThreeOldNavMaterial hN hw ha hA (stationaryTaggedSlotOld hp x))))
    (texOriginalSharedRetainedWriteTable (h:=h) hp hd hh hr E j .right)
    (fun w=>oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w)))))
    (fun w=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr w))
  have serialHeld:=serial lane (fun j=>cycle j _ _ _ _ _ _)
  intro q x y
  change (texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable V (texOriginalFailedDirectSerialTable lane)) q x y).writeA=x ∧
    Bobs (texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable V (texOriginalFailedDirectSerialTable lane)) q x y).writeB=Bobs y
  have actual:=serialHeld q (V x) (stationarySlotOld gr y)
  unfold texOriginalFixedGuidePlaneOldTable texOriginalDirectAViewTable
  dsimp only
  constructor
  · rw [actual.1,Equiv.symm_apply_apply]
  · unfold Bobs
    simp only [stationarySlotPayload_word,stationarySlotOld_word]
    exact Prod.ext rfl actual.2

end TwoTapes.Physical.Preparation
